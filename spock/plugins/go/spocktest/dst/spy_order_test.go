package dst_test

import (
	"slices"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest/dst"
)

// Keep the first call inside its real function until check returns.
func withPendingSpyCall(t *testing.T, spy *dst.Spy[string, int], check func()) {
	t.Helper()
	entered := make(chan struct{})
	release := make(chan struct{})
	result := make(chan int, 1)
	go func() {
		result <- spy.Invoke("first", func(arg string) int {
			close(entered)
			<-release
			return len(arg)
		})
	}()
	select {
	case <-entered:
	case got := <-result:
		t.Fatalf("first call returned %d without calling through", got)
	}
	defer func() {
		close(release)
		if got := <-result; got != len("first") {
			t.Errorf("first call returned %d, want real result %d", got, len("first"))
		}
	}()
	check()
}

func TestSpyInvocationOrder(t *testing.T) {
	spy := dst.NewSpy[string, int]().CallThrough().Return(42)
	want := []string{"first", "second"}
	withPendingSpyCall(t, spy, func() {
		if got := spy.Invoke("second", func(string) int {
			t.Fatal("second call should use the queued return")
			return 0
		}); got != 42 {
			t.Errorf("second call returned %d, want 42", got)
		}
		snapshot := spy.Calls()
		if !slices.Equal(snapshot, want) || spy.CallCount() != 2 {
			t.Errorf("while first call is pending, Calls() = %v, CallCount() = %d, want %v and 2", snapshot, spy.CallCount(), want)
		}
		if len(snapshot) > 0 {
			snapshot[0] = "changed"
		}
	})
	if got := spy.Calls(); !slices.Equal(got, want) {
		t.Errorf("after both calls returned, Calls() = %v, want %v", got, want)
	}
}

func TestSpyResetDuringCall(t *testing.T) {
	spy := dst.NewSpy[string, int]().CallThrough().Return(42)
	withPendingSpyCall(t, spy, func() {
		spy.Reset()
		if got := spy.Invoke("after", func(string) int { return 7 }); got != 7 {
			t.Errorf("call after Reset returned %d, want 7", got)
		}
	})
	if got := spy.Calls(); !slices.Equal(got, []string{"after"}) {
		t.Errorf("Calls() after Reset and pending return = %v, want [after]", got)
	}
}

func TestSpyRecordsPanickingCall(t *testing.T) {
	spy := dst.NewSpy[string, int]()
	defer func() {
		if got := recover(); got != "boom" {
			t.Errorf("recovered %v, want boom", got)
		}
		if got := spy.Calls(); !slices.Equal(got, []string{"first"}) {
			t.Errorf("Calls() after panic = %v, want [first]", got)
		}
	}()
	spy.Invoke("first", func(string) int { panic("boom") })
}

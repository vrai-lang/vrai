package dst_test

import (
	"bytes"
	"encoding/json"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest/dst"
)

type emitterKey struct {
	name string
	id   int
}

func (k emitterKey) MarshalText() ([]byte, error) {
	return []byte(k.name), nil
}

func TestEmitterRejectsDuplicateKeysBeforeWrite(t *testing.T) {
	collision := map[emitterKey]int{{"n", 1}: 1, {"n", 2}: 2}
	escaped := json.RawMessage(`{"items":[{"n":1,"other":{},"\u006e":2}]}`)
	state := map[string]int{"n": 0}
	for _, tc := range []struct {
		name string
		emit func(*dst.Emitter) error
	}{
		{"Init", func(e *dst.Emitter) error {
			return e.Init(collision)
		}},
		{"Step0 state", func(e *dst.Emitter) error {
			return e.Step0("set", escaped)
		}},
		{"Step state", func(e *dst.Emitter) error {
			return e.Step("set", []any{1}, map[string]any{"items": []any{collision}})
		}},
		{"Step args", func(e *dst.Emitter) error {
			return e.Step("set", []any{1, escaped}, state)
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var buf bytes.Buffer
			e := dst.NewEmitter(&buf)
			if err := e.Init(state); err != nil {
				t.Fatal(err)
			}
			first := tc.emit(e)
			if first == nil {
				t.Error("accepted duplicate JSON key")
			}
			if err := e.Step0("", state); err == nil {
				t.Fatal("accepted empty action")
			}
			if err := e.Flush(); err != nil {
				t.Fatal(err)
			}
			if got := e.Err(); got != first {
				t.Errorf("Err() = %v, want first error %v", got, first)
			}
			if got, want := buf.String(), `{"state":{"n":0}}`+"\n"; got != want {
				t.Errorf("Flush wrote %q, want %q", got, want)
			}
		})
	}
}

type countedObject struct {
	calls int
}

func (o *countedObject) MarshalJSON() ([]byte, error) {
	o.calls++
	return []byte(`{"n":"<&>"}`), nil
}

func TestEmitterPreservesEncodedBytes(t *testing.T) {
	var buf bytes.Buffer
	e := dst.NewEmitter(&buf)
	var arg, state countedObject
	numbers := map[emitterKey]uint64{{"n", 1}: 18446744073709551615, {"m", 2}: 2}
	if err := e.Step("<set>", []any{&arg, numbers, json.RawMessage(`{"n":1e400}`)}, &state); err != nil {
		t.Fatal(err)
	}
	if err := e.Flush(); err != nil {
		t.Fatal(err)
	}
	if arg.calls != 1 || state.calls != 1 {
		t.Fatalf("MarshalJSON calls: arg %d, state %d, want one each", arg.calls, state.calls)
	}
	want := `{"action":"<set>","args":[{"n":"<&>"},{"m":2,"n":18446744073709551615},{"n":1e400}],"state":{"n":"\u003c\u0026\u003e"}}` + "\n"
	if got := buf.String(); got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
}

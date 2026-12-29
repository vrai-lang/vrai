package spocktest_test

import (
	"bytes"
	"encoding/json"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

type traceKey struct {
	name string
	id   int
}

func (k traceKey) MarshalText() ([]byte, error) {
	return []byte(k.name), nil
}

func TestTraceRejectsDuplicateKeysWithoutAppending(t *testing.T) {
	collision := map[traceKey]int{{"n", 1}: 1, {"n", 2}: 2}
	state := map[string]int{"n": 0}

	t.Run("Init", func(t *testing.T) {
		tr := spocktest.NewTrace()
		if err := tr.Init(collision); err == nil {
			t.Error("Init accepted colliding text keys")
		}
		if data, err := tr.NDJSON(); tr.Len() != 0 || data != nil || err == nil {
			t.Fatalf("want empty trace, got Len %d, NDJSON %q, error %v", tr.Len(), data, err)
		}
	})

	for _, tc := range []struct {
		name   string
		record func(*spocktest.Trace) error
	}{
		{"Step state", func(tr *spocktest.Trace) error {
			return tr.Step("set", map[string]any{"items": []any{collision}})
		}},
		{"Step args", func(tr *spocktest.Trace) error {
			return tr.Step("set", state, 1, map[string]any{"item": collision})
		}},
		{"Observe", func(tr *spocktest.Trace) error {
			return tr.Observe(json.RawMessage(`{"items":[{"n":1,"other":{},"\u006e":2}]}`))
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tr := spocktest.NewTrace()
			if err := tr.Init(state); err != nil {
				t.Fatal(err)
			}
			before, err := tr.NDJSON()
			if err != nil {
				t.Fatal(err)
			}
			if err := tc.record(tr); err == nil {
				t.Error("accepted duplicate JSON key")
			}
			after, err := tr.NDJSON()
			if err != nil || tr.Len() != 1 || !bytes.Equal(before, after) {
				t.Fatalf("trace changed from %q to %q, Len %d, error %v", before, after, tr.Len(), err)
			}
		})
	}
}

func TestTracePreservesDistinctKeysAndNumbers(t *testing.T) {
	tr := spocktest.NewTrace()
	state := map[traceKey]uint64{{"n", 1}: 18446744073709551615, {"m", 2}: 2}
	args := json.RawMessage(`[{"n":1e400},{"n":"n"}]`)
	if err := tr.Step("set", state, args); err != nil {
		t.Fatal(err)
	}
	got, err := tr.NDJSON()
	if err != nil {
		t.Fatal(err)
	}
	want := `{"action":"set","args":[[{"n":1e400},{"n":"n"}]],"state":{"m":2,"n":18446744073709551615}}` + "\n"
	if string(got) != want {
		t.Fatalf("got %s, want %s", got, want)
	}
}

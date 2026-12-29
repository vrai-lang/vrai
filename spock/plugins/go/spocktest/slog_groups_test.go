package spocktest_test

import (
	"bytes"
	"encoding/json"
	"log/slog"
	"reflect"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

type slogEvent struct {
	Action string         `json:"action"`
	State  map[string]any `json:"state"`
}

func checkSlogEvents(t *testing.T, rec *spocktest.Recorder, want ...slogEvent) {
	t.Helper()
	raw, err := rec.Trace().NDJSON()
	if err != nil {
		t.Fatal(err)
	}
	if rec.Trace().Len() != len(want) {
		t.Fatalf("want %d events, got %s", len(want), raw)
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	for i, expected := range want {
		var got slogEvent
		if err := dec.Decode(&got); err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(got, expected) {
			t.Errorf("event %d: got %+v, want %+v", i, got, expected)
		}
	}
}

func TestExpectSlogWithKeepsGroupDepth(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", spocktest.Partial())
	log := rec.Logger().With("n", 1).WithGroup("cell").With("n", 2).WithGroup("inner")
	log.Info("init", "n", 3)

	checkSlogEvents(t, rec, slogEvent{State: map[string]any{
		"n": 1.0,
		"cell": map[string]any{
			"n":     2.0,
			"inner": map[string]any{"n": 3.0},
		},
	}})
}

func TestExpectSlogSiblingAndEmptyGroups(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", spocktest.Partial())
	parent := rec.Logger().With("id", "base")
	left := parent.WithGroup("left").With("x", 1)
	right := parent.WithGroup("right").With("y", 2)

	left.WithGroup("").Info("init", "z", 3)
	right.WithGroup("unused").Info("observe")
	parent.Info("observe")

	checkSlogEvents(t, rec,
		slogEvent{State: map[string]any{"id": "base", "left": map[string]any{"x": 1.0, "z": 3.0}}},
		slogEvent{State: map[string]any{"id": "base", "right": map[string]any{"y": 2.0}}},
		slogEvent{State: map[string]any{"id": "base"}},
	)
}

func TestExpectSlogDroppedAttrsLeaveStateUnchanged(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", spocktest.Partial())
	log := rec.Logger()
	log.WithGroup("cell").Info("init", "skip", func() {})
	log.With("cell", 7).WithGroup("cell").Info("observe", "skip", func() {})
	log.WithGroup("cell").Info("observe", slog.Group("", "skip", func() {}))
	log.Info("observe", slog.Group("cell", "skip", func() {}))

	checkSlogEvents(t, rec,
		slogEvent{State: map[string]any{}},
		slogEvent{State: map[string]any{"cell": 7.0}},
		slogEvent{State: map[string]any{}},
		slogEvent{State: map[string]any{}},
	)
}

func TestExpectSlogKeepsEncodableGroupAttrs(t *testing.T) {
	t.Parallel()
	rec := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", spocktest.Partial())
	log := rec.Logger().WithGroup("cell")
	log.Info("init", "skip", func() {}, "n", 1,
		slog.Group("inner", "skip", func() {}, slog.Group("", "x", 2)))
	log.Info("observe", "data", map[string]any{})

	checkSlogEvents(t, rec,
		slogEvent{State: map[string]any{"cell": map[string]any{
			"n":     1.0,
			"inner": map[string]any{"x": 2.0},
		}}},
		slogEvent{State: map[string]any{"cell": map[string]any{"data": map[string]any{}}}},
	)
}

func TestExpectSlogGroupedMapperAndActionsOnly(t *testing.T) {
	t.Parallel()
	mapper := spocktest.WithSlogMapper(func(r slog.Record) (string, string, any, bool) {
		return "init", "", map[string]any{"message": r.Message, "count": r.NumAttrs()}, true
	})
	mapped := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", mapper)
	mapped.Logger().With("id", 1).WithGroup("cell").Info("ready", "n", 2)
	checkSlogEvents(t, mapped, slogEvent{State: map[string]any{"message": "ready", "count": 1.0}})

	actions := spocktest.Expect(&fakeTB{TB: t}, stockLedgerSpec(t), "conserved", spocktest.WithFields(false))
	log := actions.Logger().With("id", 1).WithGroup("cell")
	log.Info("init", "n", 2)
	log.Info("reserve", "n", 3)
	checkSlogEvents(t, actions, slogEvent{State: map[string]any{}}, slogEvent{Action: "reserve", State: map[string]any{}})
}

package dst_test

import (
	"encoding/json"
	"math"
	"reflect"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest/dst"
)

func TestCtlReplyPayload(t *testing.T) {
	for _, tc := range []struct {
		op, field string
		call      func(*dst.Ctl) (any, error)
		empty     any
		populated any
		wrong     any
	}{
		{"vfs.power_loss", "power_losses", func(c *dst.Ctl) (any, error) {
			return c.VFSPowerLoss()
		}, uint64(0), uint64(math.MaxUint64), "3"},
		{"vfs.corrupt_file", "changed", func(c *dst.Ctl) (any, error) {
			return c.VFSCorruptFile("/wal.log", 0, 1)
		}, false, true, "false"},
		{"time.advance_ms", "wall_ms", func(c *dst.Ctl) (any, error) {
			return c.TimeAdvanceMs(1)
		}, uint64(0), uint64(123), 1.5},
		{"time.jump_wall_ms", "wall_ms", func(c *dst.Ctl) (any, error) {
			return c.TimeJumpWallMs(-1)
		}, uint64(0), uint64(456), true},
		{"trace.read", "events", func(c *dst.Ctl) (any, error) {
			return c.TraceRead("")
		}, []dst.TraceEvent{}, []dst.TraceEvent{
			{Channel: "vfs", AtMS: 100, Event: json.RawMessage(`{"op":"power_loss"}`)},
		}, map[string]any{}},
	} {
		t.Run(tc.op, func(t *testing.T) {
			call := func(t *testing.T, reply map[string]any) (any, error) {
				t.Helper()
				dev := &fakeCtlDevice{handler: func(map[string]any) map[string]any { return reply }}
				ctl := dst.NewCtl(dev)
				defer ctl.Close()
				got, err := tc.call(ctl)
				if len(dev.requests) != 1 || dev.requests[0]["op"] != tc.op {
					t.Fatalf("want one %s request, got %v", tc.op, dev.requests)
				}
				return got, err
			}

			invalid := map[string]map[string]any{
				"missing":    {"ok": true},
				"null":       {"ok": true, tc.field: nil},
				"wrong_type": {"ok": true, tc.field: tc.wrong},
				"wrong_case": {"ok": true, strings.ToUpper(tc.field): tc.populated},
			}
			if _, counter := tc.empty.(uint64); counter {
				invalid["negative"] = map[string]any{"ok": true, tc.field: -1}
			}
			for name, reply := range invalid {
				t.Run(name, func(t *testing.T) {
					if got, err := call(t, reply); err == nil {
						t.Fatalf("accepted %v as %#v, want error", reply, got)
					}
				})
			}
			for _, want := range []any{tc.empty, tc.populated} {
				got, err := call(t, map[string]any{"ok": true, tc.field: want, "extra": 1})
				if err != nil || !reflect.DeepEqual(got, want) {
					t.Errorf("got %#v, %v, want %#v", got, err, want)
				}
			}
			if _, err := call(t, map[string]any{"ok": false, "error": "denied"}); err == nil || !strings.Contains(err.Error(), "denied") {
				t.Errorf("host error lost, got %v", err)
			}
		})
	}
}

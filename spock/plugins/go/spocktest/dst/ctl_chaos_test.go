package dst_test

import (
	"maps"
	"reflect"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest/dst"
)

func TestCtlFaultsChaos(t *testing.T) {
	call := func(t *testing.T, reply map[string]any) (dst.ChaosStatus, error) {
		t.Helper()
		dev := &fakeCtlDevice{handler: func(map[string]any) map[string]any { return reply }}
		ctl := dst.NewCtl(dev)
		defer ctl.Close()
		got, err := ctl.FaultsChaos(dst.IntensityMedium, "vfs")
		want := map[string]any{"op": "faults.chaos", "intensity": "medium", "domains": []any{"vfs"}}
		if len(dev.requests) != 1 || !reflect.DeepEqual(dev.requests[0], want) {
			t.Fatalf("want one request %v, got %v", want, dev.requests)
		}
		return got, err
	}

	full := map[string]any{
		"ok": true, "intensity": "medium", "vfs_write_err_pct": 12, "net_drop_pct": 5, "extra": true,
	}
	for name, want := range map[string]dst.ChaosStatus{
		"zero":         {Intensity: "medium"},
		"retained_net": {Intensity: "medium", VFSWriteErrPct: 12, NetDropPct: 5},
		"byte_limit":   {Intensity: "custom", VFSWriteErrPct: 255, NetDropPct: 255},
	} {
		t.Run(name, func(t *testing.T) {
			reply := maps.Clone(full)
			reply["intensity"] = want.Intensity
			reply["vfs_write_err_pct"] = want.VFSWriteErrPct
			reply["net_drop_pct"] = want.NetDropPct
			if got, err := call(t, reply); err != nil || got != want {
				t.Fatalf("got %+v, %v, want %+v", got, err, want)
			}
		})
	}

	t.Run("host_error", func(t *testing.T) {
		got, err := call(t, map[string]any{"ok": false, "error": "chaos disabled"})
		if err == nil || err.Error() != "dst: ctl error: chaos disabled" || got != (dst.ChaosStatus{}) {
			t.Fatalf("got %+v, %v, want zero status and original host error", got, err)
		}
	})

	invalid := map[string]map[string]any{"ok_only": {"ok": true}}
	for _, field := range []string{"intensity", "vfs_write_err_pct", "net_drop_pct"} {
		missing := maps.Clone(full)
		delete(missing, field)
		invalid[field+"/missing"] = missing
		wrongCase := maps.Clone(missing)
		wrongCase[strings.ToUpper(field)] = full[field]
		invalid[field+"/wrong_case"] = wrongCase
		for name, value := range map[string]any{
			"null": nil, "wrong_type": false, "negative": -1, "fraction": 1.5, "overflow": 256,
		} {
			reply := maps.Clone(full)
			reply[field] = value
			invalid[field+"/"+name] = reply
		}
	}
	for name, reply := range invalid {
		t.Run(name, func(t *testing.T) {
			if got, err := call(t, reply); err == nil || got != (dst.ChaosStatus{}) {
				t.Fatalf("got %+v, %v, want zero status and error", got, err)
			}
		})
	}
}

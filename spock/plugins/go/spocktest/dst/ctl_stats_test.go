package dst_test

import (
	"encoding/json"
	"maps"
	"math"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest/dst"
)

func TestCtlStats(t *testing.T) {
	t.Run("vfs.stats", func(t *testing.T) {
		checkCtlStats(t, "vfs.stats", (*dst.Ctl).VFSStats, map[string]uint64{
			"writes": 1, "reads": 2, "syncs": 3, "ioerrs": 4, "enospc": 5,
			"torn_writes": 6, "power_losses": 7, "corrupts": 8, "total_bytes": math.MaxUint64, "dirty_files": 10,
		}, dst.VFSStats{
			Writes: 1, Reads: 2, Syncs: 3, IOErrs: 4, ENOSPC: 5,
			TornWrites: 6, PowerLosses: 7, Corrupts: 8, TotalBytes: math.MaxUint64, DirtyFiles: 10,
		})
	})
	t.Run("time.now", func(t *testing.T) {
		checkCtlStats(t, "time.now", (*dst.Ctl).TimeNow, map[string]uint64{
			"wall_ns": math.MaxUint64, "wall_ms": 2, "mono_ns": 3, "mono_ms": 4, "warped_ms": 5,
		}, dst.VirtualTime{WallNS: math.MaxUint64, WallMS: 2, MonoNS: 3, MonoMS: 4, WarpedMS: 5})
	})
	t.Run("net.stats", func(t *testing.T) {
		checkCtlStats(t, "net.stats", (*dst.Ctl).NetStats, map[string]uint64{
			"sent": math.MaxUint64, "dropped": 2, "duplicated": 3, "delivered": 4,
		}, dst.NetStats{Sent: math.MaxUint64, Dropped: 2, Duplicated: 3, Delivered: 4})
	})
}

func checkCtlStats[T comparable](t *testing.T, op string, method func(*dst.Ctl) (T, error), fields map[string]uint64, want T) {
	t.Helper()
	call := func(t *testing.T, reply map[string]any) (T, error) {
		t.Helper()
		dev := &fakeCtlDevice{handler: func(map[string]any) map[string]any { return reply }}
		ctl := dst.NewCtl(dev)
		defer ctl.Close()
		got, err := method(ctl)
		if len(dev.requests) != 1 || dev.requests[0]["op"] != op {
			t.Fatalf("want one %s request, got %v", op, dev.requests)
		}
		return got, err
	}

	zeros := map[string]any{"ok": true}
	full := map[string]any{"ok": true, "extra": "ignored"}
	for field, value := range fields {
		zeros[field] = 0
		full[field] = value
	}
	var zero T
	if got, err := call(t, zeros); err != nil || got != zero {
		t.Errorf("zero counters: got %+v, %v, want %+v", got, err, zero)
	}
	if got, err := call(t, full); err != nil || got != want {
		t.Errorf("populated counters: got %+v, %v, want %+v", got, err, want)
	}

	for field := range fields {
		missing := maps.Clone(full)
		delete(missing, field)
		wrongCase := maps.Clone(missing)
		wrongCase[strings.ToUpper(field)] = full[field]
		invalid := map[string]map[string]any{"missing": missing, "wrong_case": wrongCase}
		for name, value := range map[string]any{
			"null": nil, "string": "1", "negative": -1, "fraction": 1.5,
			"overflow": json.Number("18446744073709551616"),
		} {
			invalid[name] = maps.Clone(full)
			invalid[name][field] = value
		}
		for name, reply := range invalid {
			t.Run(field+"/"+name, func(t *testing.T) {
				if got, err := call(t, reply); err == nil || got != zero {
					t.Fatalf("got %+v, %v, want zero result and error", got, err)
				}
			})
		}
	}
}

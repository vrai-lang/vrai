package spocktest_test

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

func TestTraceMatrix(t *testing.T) {
	dir, golden := os.Getenv("SPOCK_MATRIX"), os.Getenv("SPOCK_GOLDEN")
	if dir == "" {
		t.Skip("run the trace-readers recipe to generate wire cases")
	}
	read := func(path string) []byte {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	rows := strings.Split(strings.TrimSpace(string(read(filepath.Join(dir, "cases.tsv")))), "\n")
	for _, row := range rows {
		fields := strings.Split(row, "\t")
		if len(fields) != 7 {
			t.Fatalf("invalid matrix row %q", row)
		}
		name, kind := fields[0], fields[3]
		input := read(filepath.Join(golden, fields[5]+".jsonl"))
		t.Run(name, func(t *testing.T) {
			tracker := spocktest.NewCoverageTracker()
			report, err := spocktest.CheckNDJSON(context.Background(), input, filepath.Join(golden, "golden.spock"), spocktest.Options{
				SpockBin: filepath.Join(dir, name), Model: fields[4], NoDaemon: true,
				RequireAllActions: fields[6] == "1", Coverage: tracker,
			})
			if tracker.Check(spocktest.CoverageRequirement{}).OK != (kind == "matches") {
				t.Errorf("unexpected coverage credit for %s", kind)
			}
			if kind == "reject" {
				var protocol *spocktest.ProtocolError
				if report != nil || !errors.As(err, &protocol) || protocol.Op != "protocol" ||
					strconv.Itoa(protocol.ExitCode) != fields[2] || protocol.Err == nil {
					t.Fatalf("expected protocol rejection at %s, got report=%v err=%v", fields[2], report, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			out := report.Outcome
			if strconv.Itoa(report.Version) != fields[1] || strconv.Itoa(report.ExitCode) != fields[2] ||
				out.Kind != kind || report.Matches() != (kind == "matches") {
				t.Fatalf("unexpected result %+v", report)
			}
			if strings.HasSuffix(name, "-null-model") {
				if report.Model != nil {
					t.Fatal("expected nil model")
				}
			} else if report.Model == nil || *report.Model != fields[4] {
				t.Fatal("model mismatch")
			}
			switch kind {
			case "matches":
				if report.Matched != 3 || report.States != 3 {
					t.Fatal(report.Summary())
				}
			case "invariant", "step_property":
				if out.Line == nil || (kind == "invariant" && (out.Name != "State::small" || *out.Line != 4)) ||
					(kind == "step_property" && (out.Name != "State::steady" || *out.Line != 2)) {
					t.Fatal(report.Summary())
				}
			case "diverges":
				count := 1
				if strings.HasSuffix(name, "-sample") {
					count = 3
				}
				if report.Matched != 1 || report.States != 2 || out.Line == nil || *out.Line != 2 || len(out.Misses) != count {
					t.Fatal(report.Summary())
				}
			case "coverage":
				want := []string{"first", "second"}
				if fields[6] == "1" {
					want = []string{"actions covered 1/3: missing State::jump, State::drift"}
				}
				if !slices.Equal(out.Errors, want) || !strings.Contains(report.Summary(), "coverage errors:") {
					t.Fatal(report.Summary())
				}
			case "error":
				if !strings.Contains(out.Message, "State::nope") || !strings.Contains(report.Summary(), out.Message) {
					t.Fatal(report.Summary())
				}
			}
		})
	}
}

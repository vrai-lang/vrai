package spocktest_test

import (
	"context"
	"encoding/json"
	"errors"
	"maps"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

func TestTraceMatrixCounts(t *testing.T) {
	golden := filepath.Join("..", "..", "..", "crates", "spock", "tests", "golden", "trace")
	read := func(name string) []byte {
		t.Helper()
		data, err := os.ReadFile(filepath.Join(golden, name))
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	input := read("matches.jsonl")
	var match map[string]json.RawMessage
	if err := json.Unmarshal(read("matches.json"), &match); err != nil {
		t.Fatal(err)
	}

	type counts struct {
		states, matched, most int
		generated             uint64
	}
	for version := 1; version <= 3; version++ {
		doc := maps.Clone(match)
		doc["version"] = json.RawMessage(strconv.Itoa(version))
		if version < 3 {
			delete(doc, "unchecked")
		}
		if version == 1 {
			delete(doc, "mode")
			delete(doc, "search")
		}
		check := func(name string, report map[string]json.RawMessage, exit int, want *counts) {
			t.Run("v"+strconv.Itoa(version)+"/"+name, func(t *testing.T) {
				data, err := json.Marshal(report)
				if err != nil {
					t.Fatal(err)
				}
				peer := filepath.Join(t.TempDir(), "spock")
				script := "#!/bin/sh\ncat >/dev/null || exit 101\ncat \"$0.json\" || exit 101\nexit " + strconv.Itoa(exit) + "\n"
				if err := os.WriteFile(peer, []byte(script), 0o700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(peer+".json", data, 0o600); err != nil {
					t.Fatal(err)
				}
				tracker := spocktest.NewCoverageTracker()
				got, err := spocktest.CheckNDJSON(context.Background(), input, filepath.Join(golden, "golden.spock"), spocktest.Options{
					SpockBin: peer, Model: "checked", NoDaemon: true, Coverage: tracker,
				})
				credited := tracker.Check(spocktest.CoverageRequirement{}).OK
				if want == nil {
					var protocol *spocktest.ProtocolError
					if got != nil || !errors.As(err, &protocol) || protocol.Op != "protocol" || protocol.ExitCode != exit || protocol.Err == nil || credited {
						t.Fatalf("expected protocol rejection at exit %d, got matches=%t credit=%t err=%v", exit, got.Matches(), credited, err)
					}
					return
				}
				if err != nil || !got.Matches() || got.Version != version || !credited {
					t.Fatalf("expected credited match, got report=%+v credit=%t err=%v", got, credited, err)
				}
				if actual := (counts{got.States, got.Matched, got.Most, got.Generated}); actual != *want {
					t.Fatalf("got counts %+v, want %+v", actual, *want)
				}
			})
		}

		check("match", doc, 0, &counts{3, 3, 1, 7})
		check("wrong-exit", doc, spocktest.ExitDiverges, nil)
		invalid := func(name, field, token string) {
			bad := maps.Clone(doc)
			bad[field] = json.RawMessage(token)
			check(name, bad, 0, nil)
		}
		invalid("wrong-model", "model", `"other"`)
		invalid("budget", "outcome", `{"kind":"matches","cause":"budget"}`)
		// encoding/json also binds this alias, even with a later valid matched.
		invalid("case-alias", "MATCHED", "null")

		omitted, zero, maximum := maps.Clone(doc), maps.Clone(doc), maps.Clone(doc)
		for _, field := range []string{"states", "matched", "most", "generated"} {
			delete(omitted, field)
			zero[field] = json.RawMessage("0")
			maximum[field] = json.RawMessage(strconv.Itoa(math.MaxInt))
			overflow := strconv.FormatUint(uint64(math.MaxInt)+1, 10)
			if field == "generated" {
				maximum[field] = json.RawMessage("18446744073709551615")
				overflow = "18446744073709551616"
			}
			for _, token := range []string{"null", "-1", "-0", "1.5", "1e0", "true", `"1"`, overflow} {
				invalid(field+"/"+token, field, token)
			}
		}
		check("omitted", omitted, 0, &counts{})
		check("zero", zero, 0, &counts{})
		check("maximum", maximum, 0, &counts{math.MaxInt, math.MaxInt, math.MaxInt, math.MaxUint64})
	}
}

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

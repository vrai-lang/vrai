package spocktest_test

import (
	"math"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/leostera/spock/plugins/go/spocktest"
)

func TestCoverageTotalsRejectInvalidReports(t *testing.T) {
	for _, tc := range []struct {
		name   string
		prior  int
		add    int
		reason string
	}{
		{"negative", 1, -1, "negative"},
		{"overflow", math.MaxInt, 1, "overflow"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tracker := spocktest.NewCoverageTracker()
			tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{
				Stutters: tc.prior, Actions: []string{"Start"},
			}})
			tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{
				Stutters: tc.add, Actions: []string{"Finish"}, ObservedFields: []string{"done"},
				LeafActions: []string{"Bogus"}, SpecFields: []string{"bogus"},
			}})

			got := tracker.Check(spocktest.CoverageRequirement{MaxStutters: spocktest.IntPtr(0)})
			if got.OK || got.Stutters != tc.prior || !strings.Contains(got.Message, tc.reason) {
				t.Fatalf("adding %d to %d with max 0 should fail for %s and retain the total, got %+v", tc.add, tc.prior, tc.reason, got)
			}
			tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{}})
			got = tracker.Check(spocktest.CoverageRequirement{})
			if got.OK || !strings.Contains(got.Message, tc.reason) {
				t.Fatalf("invalid total must still fail without a limit, got %+v", got)
			}
			got = tracker.Check(spocktest.CoverageRequirement{
				RequireAllActions: true, RequireActions: []string{"Start", "Finish"},
				RequireAllFields: true, RequireFields: []string{"done"},
			})
			if !slices.Equal(got.MissingActions, []string{"Finish"}) || !slices.Equal(got.MissingFields, []string{"done"}) {
				t.Fatalf("invalid report changed action or field coverage: %+v", got)
			}
		})
	}
}

func TestCoverageTotalsFirstReport(t *testing.T) {
	tracker := spocktest.NewCoverageTracker()
	tracker.Record(nil)
	req := spocktest.CoverageRequirement{}
	if got := tracker.Check(req); got.OK || !strings.Contains(got.Message, "no traces") {
		t.Fatalf("nil report counted as a trace: %+v", got)
	}
	tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{Stutters: -1}})
	if got := tracker.Check(req); got.OK || got.Stutters != 0 || !strings.Contains(got.Message, "negative") {
		t.Fatalf("expected a negative stutter diagnostic on the first report, got %+v", got)
	}
}

func TestCoverageTotalsExactLimit(t *testing.T) {
	tracker := spocktest.NewCoverageTracker()
	for _, n := range []int{math.MaxInt - 1, 1, 0} {
		tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{Stutters: n}})
	}
	got := tracker.Check(spocktest.CoverageRequirement{MaxStutters: spocktest.IntPtr(math.MaxInt)})
	if !got.OK || got.Stutters != math.MaxInt {
		t.Fatalf("expected exact maximum to pass, got %+v", got)
	}
}

func TestCoverageTotalsParallel(t *testing.T) {
	tracker := spocktest.NewCoverageTracker()
	const workers = 32
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			tracker.Record(&spocktest.Report{Coverage: &spocktest.CoverageSummary{Stutters: 1}})
		}()
	}
	wg.Wait()
	got := tracker.Check(spocktest.CoverageRequirement{MaxStutters: spocktest.IntPtr(workers)})
	if !got.OK || got.Stutters != workers {
		t.Fatalf("expected all parallel contributions at the limit, got %+v", got)
	}
	got = tracker.Check(spocktest.CoverageRequirement{MaxStutters: spocktest.IntPtr(workers - 1)})
	if got.OK || got.Stutters != workers || !strings.Contains(got.Message, "exceeded max") {
		t.Fatalf("expected failure one over the limit, got %+v", got)
	}
}

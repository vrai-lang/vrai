# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/spock/trace"

class CoverageRecordTest < Minitest::Test
  ALL = { require_all_actions: true, require_all_fields: true }.freeze
  ACTIONS = %w[State::reserve State::cancel].freeze
  FIELDS = %w[free held].freeze

  def setup
    @tracker = Spock::Trace::CoverageTracker.new
    @tracker.record(report("State::reserve", "free"))
  end

  def test_failed_cancel_cannot_complete_coverage
    @tracker.record(report("State::cancel", "held", kind: "diverges", exit_code: 14))

    result = @tracker.check(**ALL)
    refute result.ok?, result.message
    assert_equal ["State::cancel"], result.missing_actions
    assert_equal ["held"], result.missing_fields
    assert_raises(Spock::Trace::ConformanceError) { @tracker.assert_coverage!(**ALL) }
  end

  def test_failed_cancel_does_not_change_totals_or_sets
    cancel = report("State::cancel", "held", kind: "diverges", exit_code: 14)
    cancel.coverage.leaf_actions = ACTIONS + ["State::ship"]
    cancel.coverage.spec_fields = FIELDS + ["shipped"]
    @tracker.record(cancel)

    assert_equal 1, @tracker.traces
    assert_equal 3, @tracker.lines
    assert_equal 1, @tracker.stutters
    assert_equal Set["State::reserve"], @tracker.actions
    assert_equal Set["free"], @tracker.fields
    assert_equal ACTIONS.to_set, @tracker.leaf_actions
    assert_equal FIELDS.to_set, @tracker.spec_fields
  end

  def test_matches_with_nonzero_exit_cannot_complete_coverage
    @tracker.record(report("State::cancel", "held", exit_code: 14))

    assert_raises(Spock::Trace::ConformanceError) { @tracker.assert_coverage!(**ALL) }
    assert_equal 1, @tracker.traces
  end

  def test_failed_outcome_with_zero_exit_cannot_complete_coverage
    @tracker.record(report("State::cancel", "held", kind: "diverges"))

    refute @tracker.check(**ALL).ok?
    assert_equal 1, @tracker.traces
  end

  def test_matching_cancel_completes_coverage_until_reset
    refute @tracker.check(**ALL).ok?
    @tracker.record(report("State::cancel", "held"))

    assert @tracker.assert_coverage!(**ALL).ok?
    assert_equal 2, @tracker.traces
    assert_equal 6, @tracker.lines
    assert_equal 2, @tracker.stutters
    assert_equal ACTIONS.to_set, @tracker.actions
    assert_equal FIELDS.to_set, @tracker.fields

    @tracker.reset!
    assert_equal 0, @tracker.traces
    assert_equal 0, @tracker.lines
    assert_equal 0, @tracker.stutters
    assert_empty @tracker.actions
    assert_empty @tracker.leaf_actions
    assert_empty @tracker.fields
    assert_empty @tracker.spec_fields
    refute @tracker.check(**ALL).ok?
  end

  def test_nil_is_ignored_and_match_without_summary_counts_only_trace_and_lines
    @tracker.record(nil)
    @tracker.record(Spock::Trace::Report.new(outcome: { "kind" => "matches" }, exit_code: 0, states: 2))

    assert_equal 2, @tracker.traces
    assert_equal 5, @tracker.lines
    assert_equal 1, @tracker.stutters
    refute @tracker.check(**ALL).ok?
  end

  private

  def report(action, field, kind: "matches", exit_code: 0)
    coverage = Spock::Trace::CoverageSummary.new(
      actions: [action], leaf_actions: ACTIONS, missing_actions: ACTIONS - [action],
      observed_fields: [field], spec_fields: FIELDS, missing_fields: FIELDS - [field],
      stutters: 1
    )
    Spock::Trace::Report.new(
      outcome: { "kind" => kind }, exit_code: exit_code, states: 3, coverage: coverage
    )
  end
end

# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/spock/trace"

class TraceActionSnapshotTest < Minitest::Test
  def test_mutating_the_callers_action_cannot_rewrite_a_step
    action = +"reserve"
    trace = Spock::Trace.new
    trace.step(action, held: 1)
    lines = trace.lines
    ndjson = trace.to_ndjson

    refute action.frozen?
    action.replace("cancel")

    assert_equal lines, trace.lines
    assert_equal ndjson.b, trace.to_ndjson.b
  end

  def test_nested_state_rejects_a_string_after_a_symbol
    assert_rejected_step { |trace| trace.step(:add, items: [{ :n => nil, "n" => 2 }]) }
  end

  def test_nested_state_rejects_a_symbol_after_a_string
    assert_rejected_step { |trace| trace.step(:add, items: [{ "n" => false, :n => 2 }]) }
  end

  def test_nested_arguments_reject_collisions_even_for_equal_values
    assert_rejected_step { |trace| trace.step(:add, {}, args: [{ :n => 1, "n" => 1 }]) }
    assert_rejected_step { |trace| trace.step(:add, {}, args: [{ "n" => 1, :n => 1 }]) }
  end

  def test_distinct_keys_and_symbols_in_separate_objects_are_preserved
    trace = Spock::Trace.new
    trace.step(:add, { n: :one, 2 => :two }, args: [{ n: 3 }])

    assert_equal [{ "action" => "add", "state" => { "n" => "one", "2" => "two" },
                    "args" => [{ "n" => 3 }] }], trace.lines
  end

  def test_recorder_still_sanitizes_hook_payloads_and_keeps_the_last_value
    recorder = Spock::Trace.record
    recorder.record_mapped([:step, :add, { item: { :n => 1, "n" => 2, callback: proc {} } }])

    assert_equal({ "item" => { "n" => 2 } }, recorder.lines.first.fetch("state"))
  end

  private

  def assert_rejected_step
    trace = Spock::Trace.new(n: 0)
    before = trace.to_ndjson

    assert_raises(ArgumentError) { yield trace }
    assert_equal before.b, trace.to_ndjson.b
  end
end

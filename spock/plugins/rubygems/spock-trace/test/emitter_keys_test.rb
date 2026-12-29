# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
require_relative "../lib/spock-trace"

class EmitterKeysTest < Minitest::Test
  def setup
    @io = StringIO.new
    @out = Spock::Dst::Emitter.new(@io, autoflush: true)
  end

  { symbol_first: { n: nil, "n" => 2 }, string_first: { "n" => false, n: 2 } }.each do |order, fields|
    define_method("test_init_rejects_#{order}") do
      assert_collision { @out.init(fields) }
    end

    define_method("test_observe_rejects_nested_#{order}") do
      assert_collision { @out.observe(rows: [{ n: 1 }, fields]) }
    end

    define_method("test_step_rejects_state_#{order}") do
      assert_collision { @out.step("State::tick", fields) }
    end

    define_method("test_step_rejects_nested_argument_#{order}") do
      assert_collision { @out.step("State::tick", [{ rows: [fields] }], n: 3) }
    end
  end

  def test_distinct_ruby_keys_still_collide_across_state_and_kwargs
    assert_collision { @out.observe({ "n" => 1 }, n: 2) }
  end

  def test_kwargs_replace_the_same_key_and_objects_can_reuse_names
    @out.step("State::tick", [{ n: 1 }, { "n" => 2 }], { n: 3, "N" => 4 }, n: 5)

    assert_equal({ "action" => "State::tick", "args" => [{ "n" => 1 }, { "n" => 2 }],
                   "state" => { "n" => 5, "N" => 4 } }, JSON.parse(@io.string))
  end

  def test_circular_input_still_raises_json_nesting_error_before_output
    rows = []
    rows << rows
    assert_raises(JSON::NestingError) { @out.init(rows: rows) }
    assert_empty @io.string
  end

  private

  def assert_collision
    @out.init(n: 0)
    before = @io.string.dup
    assert_raises(ArgumentError) { yield }
    assert_equal before, @io.string
  end
end

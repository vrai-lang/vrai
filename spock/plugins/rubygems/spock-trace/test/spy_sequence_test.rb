# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/spock-trace"

class SpySequenceTest < Minitest::Test
  def test_list_runs_call_through_then_return
    assert_fifo { |spy| spy.sequence([:call_through, [:return, :cached]]) }
  end

  def test_variadic_actions_run_call_through_then_return
    assert_fifo { |spy| spy.sequence(:call_through, [:return, :cached]) }
  end

  def test_list_raises_on_second_call_then_falls_back_to_call_through
    source = [:first, :next]
    Spock::Dst::Spy.on(source, :shift) do |spy|
      spy.sequence([:call_through, [:raise, IOError, "timeout"]])

      assert_equal :first, source.shift
      error = assert_raises(IOError) { source.shift }
      assert_equal "timeout", error.message
      assert_same error, spy.calls[1].error
      assert_equal :next, source.shift
      assert_equal [:call_through, :raise, :call_through], spy.calls.map(&:mode)
    end
  end

  def test_standalone_return_tuple_keeps_array_as_one_value
    source = [:original]
    value = [:call_through, [:return, :cached]]
    Spock::Dst::Spy.on(source, :shift) do |spy|
      spy.sequence([:return, value])

      assert_same value, source.shift
      assert_equal :original, source.shift
    end
  end

  private

  def assert_fifo
    source = [:first, :next]
    spy = Spock::Dst::Spy.on(source, :shift) do |s|
      s.return_value(:fallback)
      yield s

      assert_equal :first, source.shift
      assert_equal :cached, source.shift
      assert_equal :fallback, source.shift
      s
    end

    assert_equal :next, source.shift
    assert_equal [:call_through, :return, :return], spy.calls.map(&:mode)
    assert_equal [:first, :cached, :fallback], spy.calls.map(&:result)
  end
end

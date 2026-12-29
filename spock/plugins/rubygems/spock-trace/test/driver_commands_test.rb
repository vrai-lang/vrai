# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require_relative "../lib/spock/trace"

class DriverCommandsTest < Minitest::Test
  MAX_U64 = (1 << 64) - 1

  def test_rejects_invalid_seed
    [1.5, 1.0, MAX_U64 + 1, -1, nil, true, false, "42", [], {}].each do |seed|
      assert_rejected(op: "reset", seed: seed)
    end
  end

  def test_rejects_invalid_run
    [1.5, 1.0, MAX_U64 + 1, -1, nil, true, false, "7", [], {}].each do |run|
      assert_rejected(op: "reset", run: run)
    end
  end

  def test_rejects_non_object_faults
    [[], nil, false, 0, "drop"].each do |faults|
      assert_rejected(op: "reset", faults: faults)
    end
  end

  def test_rejects_missing_or_invalid_action
    assert_rejected(op: "step")
    [nil, false, 1, [], {}, ""].each do |action|
      assert_rejected(op: "step", action: action)
    end
  end

  def test_rejects_empty_action_after_prefix
    assert_rejected(op: "step", action: "State::")
  end

  def test_rejects_present_non_array_args
    [nil, {}, "2", 2, false].each do |args|
      assert_rejected(op: "step", action: "State::inc", args: args)
    end
  end

  def test_omitted_defaults_and_quit
    replies = drive({ op: "reset" }, { op: "step", action: "inc" },
                    { op: "quit" }, { op: "reset" })

    assert_equal [[:reset, 0, 0, {}], :state, [:step, "inc", []], :state], @calls
    assert_equal [{ "state" => { "count" => 0 } }, { "state" => { "count" => 1 } }], replies
  end

  private

  def assert_rejected(command)
    replies = drive({ op: "reset", run: 7, seed: MAX_U64, faults: { drop: 10 } },
                    command, { op: "step", action: "State::inc", args: [2] })

    expected = [[:reset, 7, MAX_U64, { "drop" => 10 }], :state, [:step, "inc", [2]], :state]
    assert_equal expected, @calls, command.inspect
    assert_equal 3, replies.size
    assert_equal({ "state" => { "count" => 7 } }, replies.first)
    assert_equal ["error"], replies[1].keys, command.inspect
    assert_kind_of String, replies[1]["error"]
    refute_empty replies[1]["error"]
    assert_equal({ "state" => { "count" => 9 } }, replies.last)
  end

  def drive(*commands)
    input = StringIO.new(commands.map { |command| JSON.generate(command) }.join("\n") + "\n")
    output = StringIO.new
    @calls = []
    Spock::Trace.drive(input: input, output: output) do |driver|
      driver.on_reset do |run:, seed:, faults:|
        @calls << [:reset, run, seed, faults]
        { count: run }
      end
      driver.on_step do |sut, action, args|
        @calls << [:step, action, args]
        sut[:count] += args.fetch(0, 1)
      end
      driver.state do |sut|
        @calls << :state
        sut
      end
    end
    output.string.lines.map { |line| JSON.parse(line) }
  end
end

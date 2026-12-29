# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
require_relative "../lib/spock-trace"

class WarmCommandsTest < Minitest::Test
  U64_MAX = (1 << 64) - 1
  ENV_KEYS = %w[SPOCK_SEED SPOCK_STEPS SPOCK_FAULTS].freeze

  def setup
    @previous = ENV.values_at(*ENV_KEYS)
    ENV["SPOCK_SEED"] = "81"
    ENV["SPOCK_STEPS"] = "9"
    ENV["SPOCK_FAULTS"] = '{"delay":2}'
    @acks = StringIO.new
  end

  def teardown
    ENV_KEYS.zip(@previous) { |key, value| ENV[key] = value }
  end

  def run_frames(*frames, &block)
    input = StringIO.new(frames.map { |frame| JSON.generate(frame) + "\n" }.join)
    Spock::Dst.warm_loop(reader: input, writer: @acks, default_steps: 37, &block)
  end

  def assert_rejected(frame)
    before = ENV.values_at(*ENV_KEYS)
    seen = []
    error = assert_raises(Spock::Dst::Error) do
      run_frames({ seed: 7, steps: 3, faults: { drop: 1 } }, frame) do |seed, steps, faults|
        seen << [seed, steps, faults]
      end
      flunk "Accepted #{frame.inspect}: callbacks #{seen.inspect}, acknowledgements #{@acks.string.inspect}"
    end
    assert_includes error.message, frame.keys.first.to_s if frame.is_a?(Hash)
    assert_equal [[7, 3, { "drop" => 1 }]], seen
    assert_equal "done\n", @acks.string
    assert_equal before, ENV.values_at(*ENV_KEYS)
  end

  %i[seed steps].each do |field|
    { false: false, true: true, null: nil, string: "3", fractional: 1.5,
      float: 1.0, negative: -1, overflow: U64_MAX + 1 }.each do |kind, value|
      define_method("test_rejects_#{kind}_#{field}") { assert_rejected(field => value) }
    end
  end

  { false: false, null: nil, array: [], string: "{}", number: 0 }.each do |kind, value|
    define_method("test_rejects_#{kind}_faults") { assert_rejected(faults: value) }
  end

  def test_rejects_non_object_command
    assert_rejected("seed")
  end

  def test_omitted_fields_zero_and_u64_max_are_distinct
    seen = []
    count = run_frames({}, { seed: U64_MAX, steps: 0 }, { seed: 0, steps: U64_MAX }) do |*args|
      seen << args
    end
    assert_equal [[0, 37, {}], [U64_MAX, 0, {}], [0, U64_MAX, {}]], seen
    assert_equal 3, count
    assert_equal "done\ndone\ndone\n", @acks.string
  end

  def test_block_failure_propagates_without_acknowledgement
    failure = RuntimeError.new("seed failed")
    raised = assert_raises(RuntimeError) { run_frames({ seed: 1 }) { raise failure } }
    assert_same failure, raised
    assert_empty @acks.string
  end
end

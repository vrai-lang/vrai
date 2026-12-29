# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/spock/trace"

class DriveTerminalTest < Minitest::Test
  Drive = Spock::Trace::Drive
  ProtocolError = Spock::Trace::ProtocolError
  Adapter = Struct.new(:observe)
  SUCCESS = {
    "seeds_run" => 1, "steps" => 0, "refused" => 0, "unsupported" => 0, "taken" => {},
    "coverage" => { "actions" => [], "leaf_actions" => [], "observed_fields" => ["n"],
                    "spec_fields" => ["n"], "stutters" => 0 }
  }.freeze
  COVERAGE = {
    "failure" => "coverage", "message" => "missing action", "seed" => 7, "step" => 0,
    "inputs" => [], "trace" => ""
  }.freeze

  def drive(done = SUCCESS, status: 0, tail: "", early: false, terminal: { done: done })
    Dir.mktmpdir do |dir|
      bin = File.join(dir, "spock")
      File.write(bin, <<~RUBY)
        #!/usr/bin/env ruby
        require "json"
        require "timeout"
        STDOUT.sync = true
        Timeout.timeout(5) do
          unless #{early}
            puts JSON.generate(protocol: 1, inputs: [])
            puts JSON.generate(start: { seed: 7 })
            exit 2 unless JSON.parse(STDIN.readline) == { "state" => { "n" => 0 } }
          end
          puts #{JSON.generate(terminal).inspect}
          exit 3 unless STDIN.read.empty?
          print #{tail.inspect}
          #{status == :signal ? 'Process.kill("KILL", Process.pid)' : "exit #{status}"}
        end
      RUBY
      File.chmod(0o700, bin)
      Spock::Trace.drive("model.spock", seeds: 7..7, steps: 0, spock_bin: bin) { Adapter.new({ "n" => 0 }) }
    end
  end

  def test_complete_success_after_clean_exit
    assert_equal Drive::DriveReport.new(**SUCCESS.transform_keys(&:to_sym)), drive
  end

  def test_success_followed_by_exit_150
    error = assert_raises(ProtocolError) { drive(status: 150) }
    assert_equal 150, error.exit_code
  end

  def test_success_followed_by_signal
    error = assert_raises(ProtocolError) { drive(status: :signal) }
    assert_match(/signal/i, error.message)
  end

  def test_empty_done
    assert_raises(ProtocolError) { drive({}, status: 0) }
  end

  def test_missing_summary_fields
    SUCCESS.each_key do |field|
      assert_raises(ProtocolError, field) { drive(SUCCESS.reject { |key, _| key == field }) }
    end
  end

  def test_malformed_summary
    assert_raises(ProtocolError) { drive(nil) }
    [{ "seeds_run" => 0 }, { "steps" => nil }, { "refused" => -1 }, { "taken" => { "put" => "1" } },
     { "coverage" => {} }, { "coverage" => SUCCESS["coverage"].merge("stutters" => -1) }].each do |change|
      assert_raises(ProtocolError, change.inspect) { drive(SUCCESS.merge(change)) }
    end
  end

  def test_duplicate_done_after_stdin_closes
    assert_raises(ProtocolError) { drive(tail: JSON.generate(done: SUCCESS) + "\n") }
  end

  def test_trailing_bytes_without_newline
    error = assert_raises(ProtocolError) { drive(tail: "x" * (512 * 1024)) }
    assert_equal 0, error.exit_code, "the child must be able to finish writing and exit normally"
  end

  def test_conflicting_terminals
    assert_raises(ProtocolError) { drive(tail: JSON.generate(done: COVERAGE) + "\n") }
    assert_raises(ProtocolError) { drive(COVERAGE, status: 16, tail: JSON.generate(done: SUCCESS) + "\n") }
    assert_raises(ProtocolError) { drive(SUCCESS.merge(COVERAGE), status: 16) }
    assert_raises(ProtocolError) { drive(terminal: { done: SUCCESS, error: "broken" }) }
  end

  def test_failure_with_inconsistent_exit
    assert_raises(ProtocolError) { drive(COVERAGE, status: 0) }
    assert_raises(ProtocolError) { drive(COVERAGE, status: 150) }
    assert_raises(ProtocolError) { drive(COVERAGE.merge("failure" => "unknown"), status: 16) }
  end

  def test_other_documented_failure_exits
    { "runtime" => 150, "conformance" => 14, "refused_enabled" => 14 }.each do |kind, status|
      done = COVERAGE.merge("failure" => kind, "message" => "failed")
      error = assert_raises(Drive::Failure) { drive(done, status: status) }
      assert_equal kind, error.failure
    end
  end

  def test_coverage_failure
    error = assert_raises(Drive::Failure) { drive(COVERAGE, status: 16) }
    assert_equal ["coverage", 7, 0], [error.failure, error.seed, error.step]
    assert_includes error.message, "missing action"
  end

  def test_spec_failure_before_hello
    done = { "failure" => "spec", "message" => "cannot load model" }
    error = assert_raises(Drive::Failure) { drive(done, status: 150, early: true) }
    assert_equal "spec", error.failure
    assert_includes error.message, "cannot load model"
  end
end

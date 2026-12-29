# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/spock/trace"

class TraceProtocolTest < Minitest::Test
  GOLDEN = File.expand_path("../../../../crates/spock/tests/golden/trace", __dir__)
  SPEC = File.join(GOLDEN, "golden.spock")
  INPUT = File.read(File.join(GOLDEN, "matches.jsonl"))
  COUNTS = %w[states matched most generated].freeze
  PAIRS = { "matches" => 0, "invariant" => 12, "step_property" => 13, "diverges" => 14,
            "coverage" => 16, "gate_failed" => 16, "error" => 150 }.freeze
  Runner = Spock::Trace::Runner

  def golden(kind, version = 3)
    name = kind == "coverage" ? "gate_failed" : kind
    doc = JSON.parse(File.read(File.join(GOLDEN, "#{name}.json")))
    doc["version"] = version
    doc["outcome"]["kind"] = kind
    if version < 3
      doc.delete("unchecked")
      doc["outcome"].delete("outside_bounds")
    end
    if version == 1
      doc.delete("mode")
      doc.delete("search")
    end
    doc
  end

  def setup
    @dir = Dir.mktmpdir
    @bin = File.join(@dir, "spock")
    File.write(@bin, <<~'SH')
      #!/bin/sh
      cat >/dev/null
      cat "$0.json"
      exit "$(cat "$0.exit")"
    SH
    File.chmod(0o700, @bin)
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def reply(doc, status = 0, model = "checked")
    File.binwrite("#{@bin}.json", doc.is_a?(String) ? doc : JSON.generate(doc))
    File.write("#{@bin}.exit", status.to_s)
    { spock_bin: @bin, model: model, coverage: Spock::Trace::CoverageTracker.new }
  end

  def reject(doc, status = 0, diagnostic = /./)
    opts = reply(doc, status)
    err = assert_raises(Spock::Trace::ProtocolError) { Runner.check(INPUT, SPEC, **opts) }
    assert_match diagnostic, err.message
    assert_equal 0, opts[:coverage].traces
  end

  def test_live_trace
    (PAIRS.keys - ["coverage"] + ["gated_diverges"]).each do |kind|
      doc = golden(kind == "gated_diverges" ? "diverges" : kind)
      input = File.read(File.join(GOLDEN, doc["trace"]))
      tracker = Spock::Trace::CoverageTracker.new
      report = Runner.check(input, SPEC, model: "checked", spock_bin: Runner.find_binary, coverage: tracker,
                            require_all_actions: %w[gate_failed gated_diverges].include?(kind))
      assert_equal PAIRS.fetch(doc["outcome"]["kind"]), report.exit_code
      assert_equal [3, "checked", doc["matched"], doc["states"]], [report.version, report.model, report.matched, report.states]
      if kind == "error"
        assert_includes report.outcome["message"], "State::nope"
        refute report.outcome.key?("cause")
      else
        doc["outcome"]["kind"] = "coverage" if kind == "gate_failed"
        assert_equal doc["outcome"], report.outcome
      end
      assert_equal(kind == "matches" ? 1 : 0, tracker.traces)
    end
  end

  def test_unsupported_live_outcomes
    [["mapping_error", "mapped", "mapping_error", 17], ["strict", "m", "inconclusive", 18]].each do |name, model, kind, code|
      input = File.read(File.join(GOLDEN, "#{name}.jsonl"))
      cmd = [Runner.find_binary, "trace", SPEC, "-", "--model", model, "--json"]
      cmd << "--strict" if name == "strict"
      raw, _, status = Open3.capture3(*cmd, stdin_data: input)
      assert_equal code, status.exitstatus
      assert_equal kind, JSON.parse(raw)["outcome"]["kind"]
      opts = reply(raw, code, model)
      err = assert_raises(Spock::Trace::ProtocolError) { Runner.check(input, SPEC, **opts) }
      assert_includes err.message, kind
      assert_equal 0, opts[:coverage].traces
    end
  end

  def test_invalid_versions
    doc = golden("matches")
    doc.delete("version")
    reject(doc, 0, /version/)
    %w[null true false "1" "2" "3" 0 -1 4 1.5 2.9 3.1 4294967297 [] {} 1.0 2.0 3.0 1e0].each do |token|
      reject('{"version":' + token + "," + JSON.generate(doc)[1..], 0, /version/)
    end
  end

  [1, 2, 3].each do |version|
    COUNTS.each do |field|
      define_method("test_v#{version}_rejects_invalid_#{field}") do
        doc = golden("matches", version)
        ["3", "bad", 1.5, 1.0, -1, 2**64, true, false, nil, [], {}].each do |value|
          reject(doc.merge(field => value), 0, /#{field}/)
        end
      end
    end

    define_method("test_v#{version}_match_counts_and_defaults") do
      doc = golden("matches", version)
      omitted = doc.reject { |key, _| COUNTS.include?(key) }
      boundaries = [0, 2**64 - 1].map { |n| doc.merge(COUNTS.to_h { |key| [key, n] }) }
      [doc, omitted, *boundaries].each do |input|
        opts = reply(input)
        report = Runner.check(INPUT, SPEC, **opts)
        expected = COUNTS.map { |key| input.fetch(key, 0) }
        assert_equal expected, [report.states, report.matched, report.most, report.generated]
        assert_equal 1, opts[:coverage].traces
        assert_equal report.states, opts[:coverage].lines
      end
    end

    define_method("test_v#{version}_rejects_malformed_error_cause") do
      doc = golden("error", version)
      [true, 123, [], {}].each do |cause|
        doc["outcome"]["cause"] = cause
        reject(doc, 150, /cause/)
      end
    end

    define_method("test_v#{version}_ordinary_error_causes") do
      doc = golden("error", version)
      [nil, "", "other"].each do |cause|
        doc["outcome"]["cause"] = cause
        opts = reply(doc, 150)
        report = Runner.check(INPUT, SPEC, **opts)
        assert_equal doc["outcome"], report.outcome
        assert_equal 150, report.exit_code
        assert_equal 0, opts[:coverage].traces
        reject(doc, 20, /exit/)
      end
    end

    define_method("test_v#{version}_supported_pairs") do
      PAIRS.each do |kind, status|
        doc = golden(kind, version)
        doc["extra"] = true
        doc["outcome"]["errors"] = %w[first second] if status == 16
        doc["model"] = nil if kind == "error"
        opts = reply(doc, status)
        report = Runner.check(INPUT, SPEC, **opts)
        assert_instance_of Integer, report.version
        assert_equal [version, doc["model"], status], [report.version, report.model, report.exit_code]
        doc["outcome"]["kind"] = "coverage" if status == 16
        assert_equal doc["outcome"], report.outcome
        assert_equal(status.zero? ? 1 : 0, opts[:coverage].traces)
        next unless status == 16 || kind == "error"

        err = assert_raises(Spock::Trace::ConformanceError) { Runner.assert_conforms(INPUT, SPEC, partial: true, **opts) }
        assert_includes err.message, status == 16 ? "first\n    - second" : "State::nope"
      end
    end

    define_method("test_v#{version}_invalid_envelopes") do
      doc = golden("matches", version)
      raw = JSON.generate(doc)
      ["", "?", raw.chop, raw + "{}", raw + "]", "[]", "null"].each { |text| reject(text) }
      doc.delete("outcome")
      reject(doc)
      [nil, 1, [], {}].each { |outcome| reject(doc.merge("outcome" => outcome)) }
      [nil, 1, [], ["matches"], "bogus", "skipped"].each do |kind|
        reject(doc.merge("outcome" => { "kind" => kind }))
      end
    end

    %w[coverage gate_failed error].each do |kind|
      define_method("test_v#{version}_#{kind}_requires_diagnostics") do
        doc = golden(kind, version)
        field = kind == "error" ? "message" : "errors"
        doc["outcome"].delete(field)
        status = PAIRS.fetch(kind)
        reject(doc, status, /#{field}/)
        err = assert_raises(Spock::Trace::ProtocolError) { Runner.assert_conforms(INPUT, SPEC, **reply(doc, status)) }
        assert_includes err.message, field
        values = kind == "error" ? [nil, 3] : [nil, [], "bad", ["bad", 3]]
        values.each do |value|
          doc["outcome"][field] = value
          reject(doc, status, /#{field}/)
        end
      end
    end

    define_method("test_v#{version}_exit_and_requested_model") do
      PAIRS.each do |kind, status|
        doc = golden(kind, version)
        ([0, 2, 12, 13, 14, 16, 17, 18, 20, 150, 99] - [status]).each { |code| reject(doc, code, /exit/) }
        if kind == "error"
          doc["outcome"].delete("kind")
          reject(doc, status, /kind/)
        else
          doc.delete("model")
          reject(doc, status, /model/)
          reject(doc.merge("model" => "other"), status, /model/)
        end
      end
    end

    %w[matches error].each do |kind|
      define_method("test_v#{version}_#{kind}_rejects_budget") do
        doc = golden(kind, version)
        doc["outcome"]["cause"] = "budget"
        reject(doc, PAIRS.fetch(kind), /budget/)
        next unless kind == "error"

        [20, 2, 0].each { |code| reject(doc, code) }
        reject(doc.merge("outcome" => doc["outcome"].merge("cause" => 1)), 20)
        %w[message kind].each { |key| reject(doc.merge("outcome" => doc["outcome"].reject { |k, _| k == key }), 20) }
      end
    end

    define_method("test_v#{version}_sampled_misses_and_malformed_coverage") do
      doc = golden("diverges", version)
      outcome = doc["outcome"]
      outcome["states"] = 4
      outcome["misses"].first["why"].merge!("candidates" => 2, "allowed" => [1, 3])
      outcome["misses"] *= 3
      report = Runner.check(INPUT, SPEC, **reply(doc, 14))
      assert_equal [2, outcome], [report.states, report.outcome]
      match = golden("matches", version)
      match["coverage"].delete("spec_fields")
      reject(match, 0, /spec_fields/)
    end
  end
end

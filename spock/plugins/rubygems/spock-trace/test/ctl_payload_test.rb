# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "stringio"
require_relative "../lib/spock-trace"

class CtlPayloadTest < Minitest::Test
  def test_power_loss_requires_an_unsigned_count
    assert_counter({ "op" => "vfs.power_loss" }, "power_losses") { |ctl| ctl.vfs_power_loss }
  end

  def test_advance_requires_an_unsigned_wall_time
    assert_counter({ "op" => "time.advance_ms", "ms" => 7 }, "wall_ms") { |ctl| ctl.time_advance_ms(7) }
  end

  def test_backward_jump_requires_an_unsigned_wall_time
    request = { "op" => "time.jump_wall_ms", "delta_ms" => -7 }
    assert_counter(request, "wall_ms") { |ctl| ctl.time_jump_wall_ms(-7) }
  end

  def test_corrupt_file_requires_a_boolean
    request = { "op" => "vfs.corrupt_file", "path" => "/wal", "offset" => 2, "xor_mask" => 15 }
    assert_payload(request, "changed", [false, true], [0, 1, "true", [], {}]) do |ctl|
      ctl.vfs_corrupt_file("/wal", 2, 15)
    end
  end

  def test_trace_read_requires_an_event_array
    request = { "op" => "trace.read", "channel" => "vfs" }
    events = [{ "channel" => "vfs", "at_ms" => 10, "event" => { "op" => "fsync" } }]
    assert_payload(request, "events", [[], events], [false, 0, "[]", {}]) { |ctl| ctl.trace_read(:vfs) }
  end

  def test_acknowledgement_needs_no_result
    exchange({ "op" => "trace.disable" }, "ok" => true) do |ctl|
      assert_same ctl, ctl.trace_disable
    end
  end

  private

  def assert_counter(request, field, &operation)
    valid = [0, 42, (1 << 64) - 1]
    invalid = [-1, 1.5, 1.0, 1 << 64, "42", true, [], {}]
    assert_payload(request, field, valid, invalid, &operation)
  end

  def assert_payload(request, field, valid, invalid, &operation)
    valid.each do |value|
      reply = { "ok" => true, field => value, "extra" => 1 }
      assert_equal value, exchange(request, reply, &operation)
    end

    failure = { "ok" => false, "error" => "host rejected request" }
    error = assert_raises(Spock::Dst::CtlError) { exchange(request, failure, &operation) }
    assert_equal failure["error"], error.message
    assert_equal failure, error.response

    payloads = [{}] + [nil, *invalid].map { |value| { field => value } }
    payloads.each do |payload|
      reply = { "ok" => true }.merge(payload)
      error = assert_raises(Spock::Dst::CtlError, "#{request["op"]} accepted #{reply.inspect}") do
        exchange(request, reply, &operation)
      end
      assert_equal reply, error.response
    end
  end

  def exchange(request, reply)
    reader = StringIO.new(JSON.generate(reply) + "\n")
    writer = StringIO.new
    yield Spock::Dst::Ctl.new(reader: reader, writer: writer)
  ensure
    assert_equal [request], writer.string.lines.map { |line| JSON.parse(line) }
  end
end

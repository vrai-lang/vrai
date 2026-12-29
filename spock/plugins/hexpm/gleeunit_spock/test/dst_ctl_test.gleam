import gleam/dynamic.{type Dynamic}
import gleam/int
import gleam/string
import gleeunit_spock/dst

fn ping(reply: String) {
  dst.ctl_exchange(fn(_) { Ok(reply) }, "ping", [])
}

pub fn nested_success_does_not_override_failure_test() {
  let reply = "{\"ok\":false,\"detail\":{\"ok\":true}}"
  assert ping(reply) == Error("DstCtl(ping): " <> reply)
}

pub fn array_is_not_a_control_reply_test() {
  let reply = "[{\"ok\":true}]"
  assert ping(reply) == Error("DstCtl(ping): " <> reply)
}

pub fn trailing_garbage_invalidates_success_test() {
  let reply = "{\"ok\":true}oops"
  assert ping(reply) == Error("DstCtl(ping): " <> reply)
}

pub fn only_boolean_true_succeeds_test() {
  let reply = "{\"ok\":\"true\"}"
  assert ping(reply) == Error("DstCtl(ping): " <> reply)
  assert ping("null") == Error("DstCtl(ping): null")
  assert ping("{}") == Error("DstCtl(ping): {}")
}

pub fn success_preserves_reply_whitespace_test() {
  let reply = " \t{\"detail\":{\"ok\":false}, \"ok\" : \ttrue }  "
  assert ping(reply) == Ok(reply)
}

pub fn transport_errors_keep_the_operation_test() {
  let result = dst.ctl_exchange(fn(_) { Error("offline") }, "ping", [])
  assert result == Error("DstCtl(ping): offline")
}

pub fn time_advance_sends_milliseconds_test() {
  // The file transport writes a request, then reads from the same offset.
  // Reserve the request line so the host reply immediately follows it.
  let request = "{\"op\":\"time.advance_ms\",\"ms\":42}\n"
  let reply = "{\"ok\":true,\"wall_ms\":42,\"mono_ms\":42}"
  let path = "build/dst-ctl-" <> int.to_string(int.random(1_000_000_000))
  let _ = write_file(path, string.repeat(" ", string.length(request)) <> reply)
  let result = dst.time_advance(path, 42)
  let contents = read_text(path, "utf8")
  let _ = delete_file(path)
  assert contents == request <> reply
  assert result == Ok(reply)
}

@external(erlang, "file", "write_file")
@external(javascript, "node:fs", "writeFileSync")
fn write_file(path: String, contents: String) -> Dynamic

@external(erlang, "file", "delete")
@external(javascript, "node:fs", "unlinkSync")
fn delete_file(path: String) -> Dynamic

@external(erlang, "file", "read_file")
fn read_file(path: String) -> Result(String, Dynamic)

@external(javascript, "node:fs", "readFileSync")
fn read_text(path: String, _encoding: String) -> String {
  let assert Ok(contents) = read_file(path)
  contents
}

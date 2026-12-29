import Foundation
import SpockTrace
import XCTest

final class TraceMatrixTests: XCTestCase {
    func testTraceMatrixCounts() throws {
        let golden = URL(fileURLWithPath: #filePath).deletingLastPathComponent()
            .appendingPathComponent("../../../../../crates/spock/tests/golden/trace").standardizedFileURL
        let input = try String(contentsOf: golden.appendingPathComponent("matches.jsonl"), encoding: .utf8)
        let spec = golden.appendingPathComponent("golden.spock").path
        let data = try Data(contentsOf: golden.appendingPathComponent("matches.json"))
        let goldenMatch = try XCTUnwrap(JSONSerialization.jsonObject(with: data) as? [String: Any])

        let files = FileManager.default
        let dir = files.temporaryDirectory.appendingPathComponent(UUID().uuidString)
        try files.createDirectory(at: dir, withIntermediateDirectories: false)
        defer { try? files.removeItem(at: dir) }
        let peer = dir.appendingPathComponent("spock")
        let requirement = CoverageRequirement(requireActions: ["State::incr"])

        func check(_ json: String, tracker: CoverageTracker, exit: Int32 = 0) throws -> Report {
            try json.write(to: peer.appendingPathExtension("json"), atomically: true, encoding: .utf8)
            let script = "#!/bin/sh\ncat >/dev/null\ncat \"$0.json\"\nexit \(exit)\n"
            try script.write(to: peer, atomically: true, encoding: .utf8)
            try files.setAttributes([.posixPermissions: 0o700], ofItemAtPath: peer.path)
            let options = Options(model: "checked", spockBin: peer.path, coverage: tracker, daemon: false)
            return try SpockTrace.checkNDJSON(input, spec: spec, options: options)
        }

        func reject(_ json: String, _ label: String, exit: Int32 = 0) throws {
            let tracker = CoverageTracker()
            let before = tracker.check(requirement)
            do {
                let report = try check(json, tracker: tracker, exit: exit)
                XCTFail("\(label) returned \(report.outcome) on exit \(report.exitCode), states \(report.states)")
            } catch let error as SpockProtocolError {
                XCTAssertEqual(error.exitCode, exit, label)
                XCTAssertFalse(error.message.isEmpty, label)
            }
            XCTAssertEqual(tracker.check(requirement), before, label)
        }

        func encode(_ doc: [String: Any]) throws -> String {
            String(decoding: try JSONSerialization.data(withJSONObject: doc), as: UTF8.self)
        }

        func accept(_ json: String, version: Int, counts: [Int], generated: UInt64) throws {
            let tracker = CoverageTracker()
            let report = try check(json, tracker: tracker)
            XCTAssertEqual(report.version, version)
            XCTAssertEqual(report.outcome, .matches)
            XCTAssertEqual(report.exitCode, 0)
            XCTAssertEqual([report.states, report.matched, report.most], counts)
            XCTAssertEqual(report.generated, generated)
            XCTAssertTrue(tracker.check(requirement).ok)
        }

        let keys = ["states", "matched", "most", "generated"]
        for version in 1...3 {
            var match = goldenMatch
            match["version"] = version
            if version < 3 { match.removeValue(forKey: "unchecked") }
            if version == 1 {
                match.removeValue(forKey: "mode")
                match.removeValue(forKey: "search")
            }
            let normal = try encode(match)
            try accept(normal, version: version, counts: [3, 3, 1], generated: 7)
            try reject(normal, "v\(version) wrong exit", exit: 14)
            var wrongModel = match
            wrongModel["model"] = "other"
            try reject(encode(wrongModel), "v\(version) wrong model")
            var budget = match
            budget["outcome"] = ["kind": "matches", "cause": "budget"]
            try reject(encode(budget), "v\(version) misplaced budget")
            budget["outcome"] = ["kind": "error", "message": "limit", "cause": "budget"]
            for status: Int32 in [20, 150] {
                try reject(encode(budget), "v\(version) budget \(status)", exit: status)
            }

            for key in keys { match.removeValue(forKey: key) }
            let omitted = try encode(match)
            // Keep exact wire tokens, including signed zero, exponents and UInt64.max.
            func withCounts(_ fields: String) -> String {
                "{\(fields),\(omitted.dropFirst())"
            }
            try accept(omitted, version: version, counts: [0, 0, 0], generated: 0)
            try accept(withCounts(#""states":0,"matched":0,"most":0,"generated":0"#),
                       version: version, counts: [0, 0, 0], generated: 0)
            let maxima = #""states":\#(Int.max),"matched":\#(Int.max),"most":\#(Int.max),"generated":\#(UInt64.max)"#
            try accept(withCounts(maxima), version: version, counts: [.max, .max, .max], generated: .max)
            let nested = #""extra":[{"states":false},"\"generated\":-1}"],"mo\u0073t" : 2 "#
            try accept(withCounts(nested), version: version, counts: [0, 0, 2], generated: 0)
            try reject(withCounts(#""sta\u0074es":null,"states":3"#), "v\(version) masked null")
            let wide = try XCTUnwrap(withCounts(#""matched":false"#).data(using: .utf16LittleEndian))
            try reject(String(decoding: wide, as: UTF8.self), "v\(version) UTF-16 boolean")

            for key in keys {
                let overflow = key == "generated" ? "18446744073709551616" : String(UInt64(Int.max) + 1)
                let invalid = [#""bad""#, #""1""#, "null", "-1", "-0", "1.5", "1.0", "1e0",
                               "true", "false", "[]", "{}", overflow]
                for token in invalid {
                    try reject(withCounts("\"\(key)\":\(token)"), "v\(version) \(key)=\(token)")
                }
            }
        }
    }

    func testTraceMatrix() throws {
        let env = ProcessInfo.processInfo.environment
        guard let dir = env["SPOCK_MATRIX"] else {
            throw XCTSkip("run the trace-readers recipe to generate wire cases")
        }
        let golden = try XCTUnwrap(env["SPOCK_GOLDEN"])
        let rows = try String(contentsOfFile: "\(dir)/cases.tsv", encoding: .utf8).split(separator: "\n")
        XCTAssertFalse(rows.isEmpty)
        for row in rows {
            let fields = row.split(separator: "\t").map(String.init)
            let name = fields[0], kind = fields[3], model = fields[4], gate = fields[6] == "1"
            let status = try XCTUnwrap(Int32(fields[2]))
            let input = try String(contentsOfFile: "\(golden)/\(fields[5]).jsonl", encoding: .utf8)
            let options = Options(model: model, spockBin: "\(dir)/\(name)", requireAllActions: gate, daemon: false)
            do {
                let report = try SpockTrace.checkNDJSON(input, spec: "\(golden)/golden.spock", options: options)
                XCTAssertEqual(report.version, Int(fields[1]), name)
                XCTAssertEqual(report.exitCode, status, name)
                XCTAssertEqual(report.model, name.hasSuffix("-null-model") ? nil : model, name)
                XCTAssertEqual(report.matches, kind == "matches", name)
                switch kind {
                case "matches":
                    XCTAssertEqual(report.outcome, .matches, name)
                    XCTAssertEqual([report.matched, report.states], [3, 3], name)
                case "invariant":
                    XCTAssertEqual(report.outcome, .invariant(name: "State::small", line: 4), name)
                case "step_property":
                    XCTAssertEqual(report.outcome, .stepProperty(name: "State::steady", line: 2), name)
                case "diverges":
                    XCTAssertEqual(report.outcome, .diverges(line: 2), name)
                    XCTAssertEqual([report.matched, report.states], [1, 2], name)
                    XCTAssertEqual(report.misses.count, name.hasSuffix("-sample") ? 3 : 1, name)
                case "coverage":
                    let errors = gate ? ["actions covered 1/3: missing State::jump, State::drift"] : ["first", "second"]
                    XCTAssertEqual(report.outcome, .coverage(errors: errors), name)
                    XCTAssertTrue(report.summary.contains("coverage errors:"), name)
                case "error":
                    guard case let .checkerError(message) = report.outcome else {
                        XCTFail("\(name) expected checker error")
                        continue
                    }
                    XCTAssertTrue(message.contains("State::nope"), name)
                    XCTAssertTrue(report.summary.contains(message), name)
                default:
                    XCTFail("\(name) unexpectedly returned \(report.outcome)")
                }
            } catch let error as SpockProtocolError {
                XCTAssertEqual(kind, "reject", "\(name) \(error.message)")
                XCTAssertEqual(error.exitCode, status, name)
                XCTAssertFalse(error.message.isEmpty, name)
            }
        }
    }
}

import Foundation
import SpockTrace
import XCTest

final class TraceMatrixTests: XCTestCase {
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

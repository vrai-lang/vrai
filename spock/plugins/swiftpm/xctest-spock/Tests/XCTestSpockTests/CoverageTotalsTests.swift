import SpockTrace
import XCTest

final class CoverageTotalsTests: XCTestCase {
    private func report(states: Int = 1, coverage: CoverageSummary? = nil) -> Report {
        Report(
            version: 3, spec: "ledger", model: nil, trace: "orders", outcome: .matches,
            states: states, matched: states, most: 1, generated: 0, seconds: 0,
            coverage: coverage, exitCode: 0
        )
    }

    private func reserve(stutters: Int) -> CoverageSummary {
        CoverageSummary(
            actions: ["reserve"], leafActions: ["reserve", "cancel"], missingActions: ["cancel"],
            observedFields: ["held"], specFields: ["held", "free"], missingFields: ["free"],
            stutters: stutters
        )
    }

    func testStateCountsNeedNoSuiteTotal() {
        let tracker = CoverageTracker()
        tracker.record(report(states: .max))
        tracker.record(report(states: 1))
        XCTAssertTrue(tracker.check(CoverageRequirement(requireAllActions: true)).ok)
    }

    func testExactMaximumStuttersIsAccepted() {
        let tracker = CoverageTracker()
        tracker.record(report(coverage: reserve(stutters: Int.max - 1)))
        tracker.record(report(coverage: reserve(stutters: 1)))
        let result = tracker.check(CoverageRequirement(requireActions: ["reserve"], maxStutters: .max))
        XCTAssertTrue(result.ok, result.message)
        XCTAssertEqual(result.stutters, Int.max)
        XCTAssertFalse(tracker.check(CoverageRequirement(maxStutters: Int.max - 1)).ok)
    }

    func testStutterOverflowRejectsWholeReportUntilReset() {
        assertRejectedStutters(initial: .max, delta: 1)
    }

    func testNegativeStuttersCannotReduceTotalOrAddCoverage() {
        assertRejectedStutters(initial: 1, delta: -1)
    }

    func testRejectedFirstReportDoesNotCountAsATrace() {
        let tracker = CoverageTracker()
        tracker.record(report(coverage: reserve(stutters: -1)))
        let result = tracker.check(CoverageRequirement(requireActions: ["reserve"]))
        XCTAssertFalse(result.ok)
        XCTAssertEqual(result.missingActions, ["reserve"])
        XCTAssertEqual(result.stutters, 0)
        XCTAssertTrue(result.message.contains("stutter"))
        XCTAssertTrue(result.message.contains("no matching traces"))
    }

    private func assertRejectedStutters(initial: Int, delta: Int) {
        let tracker = CoverageTracker()
        tracker.record(report(coverage: reserve(stutters: initial)))
        let all = CoverageRequirement(requireAllActions: true, requireAllFields: true)
        tracker.record(report(coverage: CoverageSummary(
            actions: ["cancel"], leafActions: ["cancel", "ship"], missingActions: ["ship"],
            observedFields: ["free"], specFields: ["free", "sent"], missingFields: ["sent"],
            stutters: delta
        )))

        let result = tracker.check(all)
        XCTAssertEqual(result.stutters, initial)
        XCTAssertEqual(result.missingActions, ["cancel"])
        XCTAssertEqual(result.missingFields, ["free"])
        let unconstrained = CoverageRequirement()
        let failure = tracker.check(unconstrained)
        XCTAssertFalse(failure.ok)
        XCTAssertTrue(failure.message.contains("stutter"))
        tracker.record(report(coverage: reserve(stutters: 0)))
        XCTAssertThrowsError(try tracker.assertCoverage(unconstrained))

        tracker.reset()
        XCTAssertTrue(tracker.check(unconstrained).ok)
        XCTAssertFalse(tracker.check(all).ok)
        tracker.record(report(coverage: reserve(stutters: 1)))
        XCTAssertTrue(tracker.check(CoverageRequirement(requireFields: ["held"], maxStutters: 1)).ok)
    }
}

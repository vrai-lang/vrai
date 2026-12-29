package dev.leostera.spock.trace

import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class CoverageGateTest {
    private val tracker = CoverageTracker()
    private val strict = CoverageRequirement(requireAllActions = true, requireAllFields = true)

    private fun report(action: String, field: String, stutters: Int = 0): TraceReport {
        val actions = listOf("reserve", "cancel")
        val fields = listOf("free", "held")
        return TraceReport(
            version = 3, spec = "warehouse", model = "conserved", tracePath = "-",
            outcome = TraceOutcome("matches"), states = 2, matched = 2, most = 2,
            generated = 2L, seconds = 0.0, exitCode = SpockTrace.EXIT_MATCHES,
            coverage = CoverageSummary(
                actions = listOf(action), leafActions = actions, missingActions = actions - action,
                observedFields = listOf(field), specFields = fields, missingFields = fields - field,
                stutters = stutters,
            ),
        )
    }

    private fun assertRejected(req: CoverageRequirement, reason: String): CoverageResult {
        val result = tracker.check(req)
        assertFalse(result.ok, result.message)
        assertTrue(result.message.contains(reason), result.message)
        val failure = assertThrows(SpockConformanceException::class.java) { tracker.assertCoverage(req) }
        assertEquals(result.message, failure.message)
        return result
    }

    @Test
    fun allActionsNeedsATrace() {
        assertRejected(CoverageRequirement(requireAllActions = true), "no traces recorded")
    }

    @Test
    fun allFieldsNeedsATrace() {
        assertRejected(CoverageRequirement(requireAllFields = true), "no traces recorded")
    }

    @Test
    fun emptySuiteWithoutStrictGatesPasses() {
        tracker.assertCoverage(CoverageRequirement())
        tracker.assertCoverage(CoverageRequirement(maxStutters = 0))
    }

    @Test
    fun completeSuitePassesUntilReset() {
        tracker.record(report("reserve", "free"))
        tracker.record(report("cancel", "held"))
        tracker.assertCoverage(strict.copy(maxStutters = 0))
        tracker.reset()
        assertRejected(CoverageRequirement(requireAllActions = true), "no traces recorded")
        assertRejected(CoverageRequirement(requireAllFields = true), "no traces recorded")
    }

    @Test
    fun exactStutterLimitIsInclusive() {
        tracker.record(report("reserve", "free", Int.MAX_VALUE - 1))
        tracker.record(report("cancel", "held", 1))
        tracker.assertCoverage(strict.copy(maxStutters = Int.MAX_VALUE))
        assertRejected(strict.copy(maxStutters = Int.MAX_VALUE - 1), "exceeded")
    }

    @Test
    fun negativeStuttersCannotCancelEarlierStutters() {
        tracker.record(report("reserve", "free", 1))
        tracker.record(report("cancel", "held", -1))
        val result = assertRejected(strict.copy(maxStutters = 0), "negative")
        assertEquals(1, result.stutters)
        assertEquals(listOf("cancel"), result.missingActions)
        assertEquals(listOf("held"), result.missingFields)
    }

    @Test
    fun overflowCannotBypassZeroLimitOrCreditTheReport() {
        tracker.record(report("reserve", "free", Int.MAX_VALUE))
        tracker.record(report("cancel", "held", 1))
        assertRejected(CoverageRequirement(maxStutters = 0), "overflow")
        val result = assertRejected(strict, "overflow")
        assertEquals(Int.MAX_VALUE, result.stutters)
        assertEquals(listOf("cancel"), result.missingActions)
        assertEquals(listOf("held"), result.missingFields)
        tracker.record(report("cancel", "held"))
        assertRejected(CoverageRequirement(maxStutters = Int.MAX_VALUE), "overflow")

        tracker.reset()
        tracker.assertCoverage(CoverageRequirement())
        assertRejected(strict, "no traces recorded")
        tracker.record(report("reserve", "free"))
        tracker.record(report("cancel", "held"))
        tracker.assertCoverage(strict.copy(maxStutters = 0))
    }
}

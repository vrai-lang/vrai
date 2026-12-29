package dev.leostera.spock.trace

import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import org.junit.jupiter.api.DynamicTest
import org.junit.jupiter.api.TestFactory
import org.junit.jupiter.api.condition.EnabledIfEnvironmentVariable

class TraceMatrixTest {
    @TestFactory
    @EnabledIfEnvironmentVariable(named = "SPOCK_MATRIX", matches = ".+")
    fun traceMatrix(): List<DynamicTest> {
        val dir = Path.of(System.getenv("SPOCK_MATRIX"))
        val golden = Path.of(System.getenv("SPOCK_GOLDEN"))
        val cases = Files.readAllLines(dir.resolve("cases.tsv"))
        require(cases.isNotEmpty())
        return cases.map { row ->
            val fields = row.split('\t')
            val (name, version, status, kind, model) = fields
            DynamicTest.dynamicTest(name) {
                val input = Files.readString(golden.resolve("${fields[5]}.jsonl"))
                val gate = fields[6] == "1"
                val options = SpockOptions(model = model, spockBin = dir.resolve(name), requireAllActions = gate)
                fun read() = SpockTrace.checkNdjson(input, golden.resolve("golden.spock"), options)
                if (kind == "reject") {
                    val error = assertFailsWith<SpockProtocolException> { read() }
                    assertEquals(status.toInt(), error.exitCode)
                    assertTrue(!error.message.isNullOrBlank())
                    return@dynamicTest
                }
                val report = read()
                val out = report.outcome
                assertEquals(version.toInt(), report.version)
                assertEquals(status.toInt(), report.exitCode)
                assertEquals(if (name.endsWith("-null-model")) null else model, report.model)
                assertEquals(kind, out.kind)
                assertEquals(kind == "matches", report.matches)
                when (kind) {
                    "matches" -> assertEquals(3 to 3, report.matched to report.states)
                    "invariant" -> assertEquals("State::small" to 4, out.name to out.line)
                    "step_property" -> assertEquals("State::steady" to 2, out.name to out.line)
                    "diverges" -> {
                        assertEquals(1 to 2, report.matched to report.states)
                        assertEquals(2, out.line)
                        assertEquals(if (name.endsWith("-sample")) 3 else 1, out.misses.size)
                    }
                    "coverage" -> {
                        val errors = if (gate) listOf("actions covered 1/3: missing State::jump, State::drift")
                                     else listOf("first", "second")
                        assertEquals(errors, out.errors)
                        assertContains(report.summary(), "coverage errors:")
                    }
                    "error" -> {
                        assertContains(requireNotNull(out.message), "State::nope")
                        assertContains(report.summary(), "State::nope")
                    }
                }
            }
        }
    }
}

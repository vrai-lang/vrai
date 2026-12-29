package dev.leostera.spock.trace

import com.google.gson.JsonObject
import com.google.gson.JsonParser
import java.nio.file.Files
import java.nio.file.Path
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue
import org.junit.jupiter.api.DynamicTest
import org.junit.jupiter.api.TestFactory
import org.junit.jupiter.api.condition.EnabledIfEnvironmentVariable
import org.junit.jupiter.api.io.TempDir

class TraceMatrixTest {
    @TestFactory
    fun unsignedCounts(@TempDir dir: Path): List<DynamicTest> {
        val golden = Path.of("../../../crates/spock/tests/golden/trace")
        val input = Files.readString(golden.resolve("matches.jsonl"))
        val requirement = CoverageRequirement(requireActions = listOf("State::incr"))
        val fields = listOf("states", "matched", "most", "generated")

        fun fixture(kind: String, version: Int): JsonObject {
            val doc = JsonParser.parseString(Files.readString(golden.resolve("$kind.json"))).asJsonObject
            doc.addProperty("version", version)
            if (version < 3) doc.remove("unchecked")
            if (version == 1) {
                doc.remove("mode")
                doc.remove("search")
            }
            return doc
        }

        fun read(doc: JsonObject, status: Int, tracker: CoverageTracker): TraceReport {
            val peer = Files.createTempFile(dir, "peer", ".sh")
            Files.writeString(peer.resolveSibling("${peer.fileName}.json"), doc.toString())
            Files.writeString(peer, "#!/bin/sh\ncat >/dev/null\ncat \"\$0.json\"\nexit $status\n")
            check(peer.toFile().setExecutable(true))
            val options = SpockOptions(model = "checked", spockBin = peer, coverage = tracker)
            return SpockTrace.checkNdjson(input, golden.resolve("golden.spock"), options)
        }

        return buildList {
            for (version in 1..3) {
                val match = fixture("matches", version)
                fun accept(name: String, doc: JsonObject, expected: List<Long>) {
                    add(DynamicTest.dynamicTest("v$version-$name") {
                        val tracker = CoverageTracker()
                        val report = read(doc, 0, tracker)
                        assertTrue(report.matches)
                        assertEquals(version, report.version)
                        assertEquals(expected, listOf(report.states.toLong(), report.matched.toLong(),
                            report.most.toLong(), report.generated))
                        tracker.assertCoverage(requirement)
                    })
                }
                fun reject(name: String, doc: JsonObject, status: Int = 0) {
                    add(DynamicTest.dynamicTest("v$version-$name") {
                        val tracker = CoverageTracker()
                        val before = tracker.check(requirement)
                        val error = assertFailsWith<SpockProtocolException> {
                            val report = read(doc, status, tracker)
                            kotlin.test.fail("Accepted ${report.outcome.kind}/${report.exitCode}, coverage=${tracker.check(requirement).ok}")
                        }
                        assertEquals(status, error.exitCode)
                        assertEquals(before, tracker.check(requirement))
                    })
                }

                accept("matches", match, listOf(3L, 3L, 1L, 7L))
                accept("omitted", match.deepCopy().apply { fields.forEach { remove(it) } }, List(4) { 0L })
                accept("zero", match.deepCopy().apply { fields.forEach { addProperty(it, 0) } }, List(4) { 0L })
                val maxima = List(3) { Int.MAX_VALUE.toLong() } + Long.MAX_VALUE
                accept("maxima", match.deepCopy().apply {
                    fields.zip(maxima).forEach { (field, value) -> addProperty(field, value) }
                }, maxima)

                for (field in fields) {
                    val overflow = if (field == "generated") "9223372036854775808" else "2147483648"
                    for (token in listOf("null", "-1", "-0", "1.5", "1.0", "1e0", "true", "\"1\"", "[]", "{}", overflow)) {
                        reject("$field=$token", match.deepCopy().apply { add(field, JsonParser.parseString(token)) })
                    }
                }
                reject("exit", match, 20)
                reject("model", match.deepCopy().apply { addProperty("model", "other") })
                reject("budget", fixture("error", version).apply {
                    getAsJsonObject("outcome").addProperty("cause", "budget")
                }, 150)
            }
        }
    }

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

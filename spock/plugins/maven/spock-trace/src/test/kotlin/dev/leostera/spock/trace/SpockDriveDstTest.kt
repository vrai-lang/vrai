package dev.leostera.spock.trace

import com.google.gson.JsonElement
import com.google.gson.JsonParser
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import java.io.StringReader
import java.io.StringWriter

class SpockDriveDstTest {
    @Test
    fun `SpockDrive handles reset, step, refusal, error, and quit`() {
        var free = 2
        var held = 0
        val seenContexts = mutableListOf<DriveResetContext>()

        val driver = object : SpockDriver {
            override fun reset(context: DriveResetContext): Any {
                seenContexts.add(context)
                free = 2
                held = 0
                return mapOf("free" to free, "held" to held)
            }

            override fun step(action: String, args: List<JsonElement>): DriveStepResult =
                when (action) {
                    "reserve" -> {
                        val delta = if (args.isNotEmpty()) args[0].asInt else 1
                        if (free < delta) {
                            DriveStepResult(mapOf("free" to free, "held" to held), DriveOutcome.REFUSED)
                        } else {
                            free -= delta
                            held += delta
                            DriveStepResult(mapOf("free" to free, "held" to held))
                        }
                    }
                    "cancel" -> {
                        if (held <= 0) throw SpockDriveException("no held stock")
                        held -= 1
                        free += 1
                        DriveStepResult(mapOf("free" to free, "held" to held))
                    }
                    else -> throw SpockDriveException("unknown action: $action")
                }
        }

        val input = listOf(
            """{"op":"reset","run":2,"seed":42,"faults":{"drop":10}}""",
            """{"op":"step","action":"State::reserve","args":[1]}""",
            """{"op":"step","action":"State::reserve","args":[5]}""",
            """{"op":"step","action":"State::cancel","args":[]}""",
            """{"op":"step","action":"State::bogus","args":[]}""",
            """{"op":"quit"}""",
            """{"op":"step","action":"State::reserve","args":[]}""",
        ).joinToString("\n") + "\n"

        val out = StringWriter()
        SpockDrive.serve(driver, StringReader(input), out)
        val lines = out.toString().trim().lines().map { JsonParser.parseString(it).asJsonObject }

        assertEquals(5, lines.size)
        assertEquals(1, seenContexts.size)
        assertEquals(42L, seenContexts[0].seed)
        assertEquals(2, lines[0].getAsJsonObject("state").get("free").asInt)
        assertEquals("took", lines[1].get("outcome").asString)
        assertEquals(1, lines[1].getAsJsonObject("state").get("held").asInt)
        assertEquals("refused", lines[2].get("outcome").asString)
        assertEquals(2, lines[3].getAsJsonObject("state").get("free").asInt)
        assertTrue(lines[4].get("error").asString.contains("unknown action"))
    }

    @Test
    fun `DstEnv, DstRng, and DstEmitter work deterministically`() {
        val env = mapOf("SPOCK_SEED" to "42", "SPOCK_STEPS" to "25", "SPOCK_FAULTS" to """{"crash":20}""")
        assertEquals(42L, DstEnv.seed(env = env))
        assertEquals(25, DstEnv.steps(env = env))
        assertEquals(20, DstEnv.faultPct("crash", env = env))
        assertEquals(0, DstEnv.faultPct("missing", env = env))
        assertTrue(DstEnv.isDst(env = env))

        val rngA = DstRng(42L)
        val rngB = DstRng(42L)
        assertEquals(rngA.nextULong(), rngB.nextULong())
        val items = mutableListOf(1, 2, 3, 4)
        rngA.shuffle(items)
        assertEquals(setOf(1, 2, 3, 4), items.toSet())

        val sw = StringWriter()
        val emitter = DstEmitter(sw)
        emitter.emitInit(mapOf("free" to 2, "held" to 0))
        emitter.emitStep("reserve", mapOf("free" to 1, "held" to 1), listOf(1))
        val emitted = sw.toString().trim().lines()
        assertEquals(2, emitted.size)
        assertTrue(emitted[0].contains("\"free\":2"))
        assertTrue(emitted[1].contains("\"action\":\"reserve\""))
    }

    @Test
    fun `DstCtl advances the host clock in milliseconds`() {
        val ctl = DstCtl(exchange = { req ->
            val request = JsonParser.parseString(req).asJsonObject
            assertEquals("time.advance_ms", request.get("op").asString)
            val ms = request.getAsJsonPrimitive("ms")
            assertTrue(ms.isNumber)
            assertEquals("125", ms.asString)
            """{"ok":true,"wall_ms":1125,"mono_ms":125}"""
        })
        assertEquals(1125L, ctl.timeAdvance(125).get("wall_ms").asLong)
    }

    @Test
    fun `DstCtl rejects a string true as an acknowledgement`() {
        val ctl = DstCtl(exchange = { """{"ok":"true"}""" })
        val error = assertThrows(DstCtlException::class.java) { ctl.ping() }
        assertEquals("ping", error.op)
    }

    @Test
    fun `DstCtl returns ping replies and preserves host errors`() {
        val ctl = DstCtl(exchange = { req ->
            when (val op = JsonParser.parseString(req).asJsonObject.get("op").asString) {
                "ping" -> """{"ok":true,"host":"spock-dst-wasm"}"""
                else -> """{"ok":false,"error":"unknown ctl op: $op"}"""
            }
        })
        assertEquals("spock-dst-wasm", ctl.ping().get("host").asString)
        val error = assertThrows(DstCtlException::class.java) { ctl.call("unknown") }
        assertEquals("unknown", error.op)
        assertEquals("DstCtl(unknown): unknown ctl op: unknown", error.message)
    }
}

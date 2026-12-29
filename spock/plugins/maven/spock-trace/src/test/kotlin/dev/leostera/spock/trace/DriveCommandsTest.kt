package dev.leostera.spock.trace

import com.google.gson.JsonElement
import com.google.gson.JsonObject
import com.google.gson.JsonParser
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.DynamicTest.dynamicTest
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.TestFactory
import java.io.StringReader
import java.io.StringWriter

class DriveCommandsTest {
    // Accept every callback so a driver-side rejection cannot mask a bad dispatch.
    private class Counter : SpockDriver {
        val resets = mutableListOf<DriveResetContext>()
        val actions = mutableListOf<String>()
        val arguments = mutableListOf<List<JsonElement>>()
        private var count = 10

        override fun reset(context: DriveResetContext): Any {
            resets.add(context)
            count = 0
            return mapOf("count" to count)
        }

        override fun step(action: String, args: List<JsonElement>): DriveStepResult {
            actions.add(action)
            arguments.add(args)
            count += if (args.isEmpty()) 1 else 2
            return DriveStepResult(mapOf("count" to count))
        }

        fun serve(vararg commands: String, stripActionPrefix: Boolean = true): List<JsonObject> {
            val output = StringWriter()
            SpockDrive.serve(this, StringReader(commands.joinToString("\n")), output, stripActionPrefix)
            return output.toString().trimEnd().lines().map { JsonParser.parseString(it).asJsonObject }
        }
    }

    @TestFactory
    fun malformedCommands() = buildList {
        val invalidNumbers = listOf("-1", "-0", "+1", "1.5", "1.0", "1e0", "null", "true", "\"1\"", "[]", "{}")
        for (value in invalidNumbers + "2147483648") add("""{"op":"reset","run":$value}""")
        for (value in invalidNumbers + "9223372036854775808") add("""{"op":"reset","seed":$value}""")
        add("""{"op":"step"}""")
        for (action in listOf("7", "true", "null", "[]", "{}", "inc", "\"\"", "\"State::\"")) {
            add("""{"op":"step","action":$action}""")
        }
        for (args in listOf("null", "{}", "2", "false", "\"[]\"")) {
            add("""{"op":"step","action":"inc","args":$args}""")
        }
    }.map { command ->
        dynamicTest(command) {
            val driver = Counter()
            val replies = driver.serve(command, """{"op":"step","action":"State::inc","args":[2]}""")
            assertEquals(emptyList<DriveResetContext>(), driver.resets)
            assertEquals(listOf("inc"), driver.actions)
            assertEquals(JsonParser.parseString("[2]").asJsonArray.toList(), driver.arguments.single())
            assertEquals(2, replies.size)
            assertEquals(setOf("error"), replies[0].keySet())
            assertTrue(replies[0]["error"].asString.isNotEmpty())
            assertEquals("took", replies[1]["outcome"].asString)
            assertEquals(12, replies[1].getAsJsonObject("state")["count"].asInt)
        }
    }

    @Test
    fun `reset preserves exact bounds and defaults only absent numbers`() {
        val driver = Counter()
        val replies = driver.serve(
            """{"op":"reset","run":2147483647,"seed":9223372036854775807}""",
            """{"op":"reset","run":0,"seed":0}""",
            """{"op":"reset"}""",
        )
        assertEquals(
            listOf(DriveResetContext(Int.MAX_VALUE, Long.MAX_VALUE), DriveResetContext(0, 0), DriveResetContext(0, 0)),
            driver.resets,
        )
        assertEquals(listOf(0, 0, 0), replies.map { it.getAsJsonObject("state")["count"].asInt })
    }

    @Test
    fun `omitted args are empty and quit stops without a reply`() {
        val driver = Counter()
        val replies = driver.serve(
            """{"op":"step","action":"State::inc"}""",
            """{"op":"quit"}""",
            """{"op":"step","action":"inc"}""",
            stripActionPrefix = false,
        )
        assertEquals(listOf("State::inc"), driver.actions)
        assertTrue(driver.arguments.single().isEmpty())
        assertEquals(11, replies.single().getAsJsonObject("state")["count"].asInt)
    }

    @Test
    fun `empty suffix is invalid even when preserving the prefix`() {
        val driver = Counter()
        val replies = driver.serve("""{"op":"step","action":"State::"}""", stripActionPrefix = false)
        assertTrue(driver.actions.isEmpty())
        assertEquals(setOf("error"), replies.single().keySet())
    }
}

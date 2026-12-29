package dev.leostera.spock.trace

import com.google.gson.JsonParser
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import org.junit.jupiter.api.Test
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource

class StrictTraceKeysTest {
    private fun collidingKeys(intFirst: Boolean) = if (intFirst) {
        linkedMapOf<Any, String>(1 to "number", "1" to "text")
    } else {
        linkedMapOf<Any, String>("1" to "text", 1 to "number")
    }

    @ParameterizedTest
    @ValueSource(booleans = [true, false])
    fun initRejectsCollidingKeys(intFirst: Boolean) {
        val trace = Trace()
        assertFailsWith<IllegalArgumentException> { trace.init(collidingKeys(intFirst)) }
        assertEquals("", trace.toNdjson())
    }

    @ParameterizedTest
    @ValueSource(booleans = [true, false])
    fun observeRejectsCollidingKeysInNestedState(intFirst: Boolean) {
        val trace = Trace(mapOf("n" to 0))
        val before = trace.toNdjson()
        assertFailsWith<IllegalArgumentException> {
            trace.observe(mapOf("items" to listOf(collidingKeys(intFirst))))
        }
        assertEquals(before, trace.toNdjson())
    }

    @ParameterizedTest
    @ValueSource(booleans = [true, false])
    fun stepRejectsCollidingKeysInNestedArgs(intFirst: Boolean) {
        val trace = Trace(mapOf("n" to 0))
        val before = trace.toNdjson()
        assertFailsWith<IllegalArgumentException> {
            trace.step("set", mapOf("n" to 1), args = listOf(0, mapOf("item" to collidingKeys(intFirst))))
        }
        assertEquals(before, trace.toNdjson())
    }

    @Test
    fun strictKeysAreUniqueWithinEachObject() {
        val trace = Trace()
        trace.step("set", mapOf(1 to "one", "01" to "other"), args = listOf(mapOf("1" to "text")))
        val record = JsonParser.parseString(trace.toNdjson()).asJsonObject
        assertEquals("one", record["state"].asJsonObject["1"].asString)
        assertEquals("other", record["state"].asJsonObject["01"].asString)
        assertEquals("text", record["args"].asJsonArray[0].asJsonObject["1"].asString)
    }

    @Test
    fun sanitizedHooksStillKeepTheLastValue() {
        val trace = Trace()
        trace.recordStep("set", collidingKeys(true), listOf(collidingKeys(false)), sanitize = true)
        val record = JsonParser.parseString(trace.toNdjson()).asJsonObject
        assertEquals("text", record["state"].asJsonObject["1"].asString)
        assertEquals("number", record["args"].asJsonArray[0].asJsonObject["1"].asString)
    }
}

using System.Text.Json;
using System.Text.Json.Nodes;
using Xunit;

namespace Spock.Trace.Tests;

public sealed class DriveCommandsTests
{
    private sealed class Counter : ISpockDriver
    {
        private int _count = 7;
        public List<DriveResetContext> Resets { get; } = new();
        public List<(string Action, IReadOnlyList<JsonElement> Args)> Steps { get; } = new();

        public object Reset(DriveResetContext context)
        {
            Resets.Add(context);
            _count = 0;
            return new { Count = _count };
        }

        public DriveStepResult Step(string action, IReadOnlyList<JsonElement> args)
        {
            Steps.Add((action, args));
            _count += args.Count == 1 && args[0].TryGetInt32(out var delta) ? delta : 1;
            return new DriveStepResult(new { Count = _count });
        }
    }

    private static JsonObject[] Serve(Counter driver, string commands, bool stripPrefix = true)
    {
        using var reader = new StringReader(commands);
        using var writer = new StringWriter();
        SpockDrive.Serve(driver, reader, writer, stripPrefix);
        return writer.ToString().Split('\n', StringSplitOptions.RemoveEmptyEntries)
            .Select(line => JsonNode.Parse(line)!.AsObject()).ToArray();
    }

    [Theory]
    [InlineData("""{"op":"reset","seed":9223372036854775808}""")]
    [InlineData("""{"op":"reset","seed":18446744073709551615}""")]
    [InlineData("""{"op":"reset","seed":-1}""")]
    [InlineData("""{"op":"reset","seed":1.5}""")]
    [InlineData("""{"op":"reset","seed":1e2}""")]
    [InlineData("""{"op":"reset","seed":"42"}""")]
    [InlineData("""{"op":"reset","seed":null}""")]
    [InlineData("""{"op":"reset","seed":true}""")]
    [InlineData("""{"op":"reset","run":2147483648}""")]
    [InlineData("""{"op":"reset","run":-1}""")]
    [InlineData("""{"op":"reset","run":1.5}""")]
    [InlineData("""{"op":"reset","run":"3"}""")]
    [InlineData("""{"op":"reset","run":null}""")]
    [InlineData("""{"op":"reset","faults":[]}""")]
    [InlineData("""{"op":"reset","faults":null}""")]
    [InlineData("""{"op":"reset","faults":false}""")]
    [InlineData("""{"op":"step"}""")]
    [InlineData("""{"op":"step","action":42}""")]
    [InlineData("""{"op":"step","action":null}""")]
    [InlineData("""{"op":"step","action":""}""")]
    [InlineData("""{"op":"step","action":"State::"}""")]
    [InlineData("""{"op":"step","action":"inc","args":null}""")]
    [InlineData("""{"op":"step","action":"inc","args":{}}""")]
    [InlineData("""{"op":"step","action":"inc","args":"2"}""")]
    public void InvalidCommandLeavesDriverUntouchedForNextStep(string command)
    {
        var driver = new Counter();
        var replies = Serve(driver, command + "\n" + """{"op":"step","action":"State::inc","args":[2]}""");

        Assert.Empty(driver.Resets);
        var step = Assert.Single(driver.Steps);
        Assert.Equal("inc", step.Action);
        Assert.Equal(2, Assert.Single(step.Args).GetInt32());
        Assert.Equal(2, replies.Length);
        Assert.Single(replies[0]);
        Assert.False(string.IsNullOrWhiteSpace(replies[0]["error"]?.GetValue<string>()));
        Assert.Equal("took", replies[1]["outcome"]!.GetValue<string>());
        Assert.Equal(9, replies[1]["state"]!["count"]!.GetValue<int>());
    }

    [Fact]
    public void ResetPreservesExactLimitsAndDefaultsOnlyOmittedFields()
    {
        var driver = new Counter();
        var replies = Serve(driver, """
            {"op":"reset","run":2147483647,"seed":9223372036854775807,"faults":{"drop":10}}
            {"op":"reset"}
            """);

        Assert.Equal(2, replies.Length);
        Assert.Collection(driver.Resets,
            context =>
            {
                Assert.Equal(int.MaxValue, context.Run);
                Assert.Equal(long.MaxValue, context.Seed);
                Assert.Equal(10, context.Faults["drop"]!.GetValue<int>());
            },
            context =>
            {
                Assert.Equal(0, context.Run);
                Assert.Equal(0L, context.Seed);
                Assert.Empty(context.Faults);
            });
    }

    [Fact]
    public void KeepingPrefixStillRequiresAnActionNameAndPreservesArgumentValues()
    {
        var driver = new Counter();
        var replies = Serve(driver, """
            {"op":"step","action":"State::"}
            {"op":"step","action":"State::inc"}
            {"op":"step","action":"record","args":[18446744073709551615,-9223372036854775808]}
            {"op":"quit"}
            {"op":"reset"}
            """, stripPrefix: false);

        Assert.Equal(3, replies.Length);
        Assert.NotNull(replies[0]["error"]);
        Assert.Empty(driver.Resets);
        Assert.Collection(driver.Steps,
            step =>
            {
                Assert.Equal("State::inc", step.Action);
                Assert.Empty(step.Args);
            },
            step =>
            {
                Assert.Equal("record", step.Action);
                Assert.Equal(ulong.MaxValue, step.Args[0].GetUInt64());
                Assert.Equal(long.MinValue, step.Args[1].GetInt64());
            });
    }
}

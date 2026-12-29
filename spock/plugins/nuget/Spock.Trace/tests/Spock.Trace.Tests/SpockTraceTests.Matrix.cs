using Xunit;

namespace Spock.Trace.Tests;

public sealed class SpockTraceTestsMatrix
{
    private static TraceReport CheckCounts(int version, string counts, CoverageTracker tracker,
        string kind = "matches", int exitCode = 0)
    {
        var dir = Directory.CreateTempSubdirectory();
        try
        {
            var peer = Path.Combine(dir.FullName, OperatingSystem.IsWindows() ? "peer.cmd" : "peer");
            var report = Path.Combine(dir.FullName, "report.json");
            var outcome = kind == "coverage"
                ? """{"kind":"coverage","errors":["missing tick"]}"""
                : System.Text.Json.JsonSerializer.Serialize(new { kind });
            File.WriteAllText(report, $$"""
                { {{counts}} "version":{{version}}, "outcome":{{outcome}},
                  "coverage":{"actions":["tick"],"stutters":1} }
                """);
            if (OperatingSystem.IsWindows())
            {
                File.WriteAllText(peer, $"@echo off\r\nset /p line=\r\ntype \"%~2\"\r\nexit /b {exitCode}\r\n");
            }
            else
            {
                File.WriteAllText(peer, $"#!/bin/sh\nread -r line\ncat \"$2\"\nexit {exitCode}\n");
                File.SetUnixFileMode(peer, UnixFileMode.UserRead | UnixFileMode.UserExecute);
            }
            return SpockChecker.CheckNdjson("{}\n", report, new SpockCheckOptions
            {
                SpockBin = peer,
                Coverage = tracker,
            });
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    public static IEnumerable<object[]> InvalidCounts()
    {
        foreach (var version in new[] { 1, 2, 3 })
        foreach (var field in new[] { "states", "matched", "most", "generated" })
        {
            var overflow = field == "generated" ? "9223372036854775808" : "2147483648";
            foreach (var value in new[] { "-1", "null", "true", "\"1\"", "1.5", overflow, $"null,\"{field}\":1" })
                yield return new object[] { version, field, value };
        }
    }

    [Theory]
    [MemberData(nameof(InvalidCounts))]
    public void TraceCountsRejectMalformedMatches(int version, string field, string value)
    {
        var tracker = new CoverageTracker();
        TraceReport? report = null;
        var error = Record.Exception(() => { report = CheckCounts(version, $"\"{field}\":{value},", tracker); });
        if (report is not null)
            Assert.Fail($"v{version} {field}={value} returned {report.Outcome.Kind}/{report.ExitCode}, " +
                $"recorded {tracker.Traces} traces and {tracker.Lines} lines");
        var protocol = Assert.IsType<SpockProtocolException>(error);
        Assert.Equal(0, protocol.ExitCode);
        Assert.Contains(field, protocol.Message);
        Assert.Equal((0, 0), (tracker.Traces, tracker.Lines));
        var coverage = tracker.Check(new CoverageRequirement { RequireActions = new[] { "tick" } });
        Assert.Equal(0, coverage.Stutters);
        Assert.False(coverage.Ok);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void TraceCountsPreserveDefaultsAndLimits(int version)
    {
        void Check(string counts, int states, int matched, int most, long generated)
        {
            var tracker = new CoverageTracker();
            var report = CheckCounts(version, counts, tracker);
            Assert.True(report.Matches);
            Assert.Equal((states, matched, most, generated),
                (report.States, report.Matched, report.Most, report.Generated));
            Assert.Equal((1, states), (tracker.Traces, tracker.Lines));
            Assert.True(tracker.Check(new CoverageRequirement { RequireActions = new[] { "tick" } }).Ok);
        }

        Check("", 0, 0, 0, 0);
        Check(""" "states":0,"matched":0,"most":0,"generated":0,""", 0, 0, 0, 0);
        Check(""" "states":2,"matched":2,"most":3,"generated":4,""", 2, 2, 3, 4);
        Check(""" "states":2147483647,"matched":2147483647,"most":2147483647,"generated":9223372036854775807,""",
            int.MaxValue, int.MaxValue, int.MaxValue, long.MaxValue);
    }

    [Theory]
    [InlineData("diverges", 14)]
    [InlineData("coverage", 16)]
    public void TraceCountsPreserveFailureExits(string kind, int exitCode)
    {
        var tracker = new CoverageTracker();
        var report = CheckCounts(3, """ "states":2,"matched":1,""", tracker, kind, exitCode);
        Assert.False(report.Matches);
        Assert.Equal((kind, exitCode, 2, 1), (report.Outcome.Kind, report.ExitCode, report.States, report.Matched));
        if (kind == "coverage") Assert.Equal("missing tick", Assert.Single(report.Outcome.Errors));
        var error = Assert.Throws<SpockProtocolException>(() =>
            CheckCounts(3, """ "most":-1,""", tracker, kind, exitCode));
        Assert.Equal(exitCode, error.ExitCode);
        Assert.Contains("most", error.Message);
        Assert.Equal((0, 0), (tracker.Traces, tracker.Lines));
    }

    private sealed class MatrixFactAttribute : FactAttribute
    {
        public MatrixFactAttribute()
        {
            if (Environment.GetEnvironmentVariable("SPOCK_MATRIX") is null)
                Skip = "Run the trace-readers recipe to generate wire cases";
        }
    }

    [MatrixFact]
    public void TraceMatrix()
    {
        var dir = Environment.GetEnvironmentVariable("SPOCK_MATRIX")!;
        var golden = Environment.GetEnvironmentVariable("SPOCK_GOLDEN")!;
        var cases = File.ReadAllLines(Path.Combine(dir, "cases.tsv"));
        Assert.NotEmpty(cases);
        var failures = new List<string>();
        foreach (var row in cases)
        {
            var fields = row.Split('\t');
            var name = fields[0];
            var status = int.Parse(fields[2]);
            var kind = fields[3];
            var input = File.ReadAllText(Path.Combine(golden, fields[5] + ".jsonl"));
            var options = new SpockCheckOptions {
                Model = fields[4], SpockBin = Path.Combine(dir, name), RequireAllActions = fields[6] == "1"
            };
            TraceReport Read() => SpockChecker.CheckNdjson(input, Path.Combine(golden, "golden.spock"), options);
            try
            {
                if (kind == "reject")
                {
                    var error = Assert.Throws<SpockProtocolException>(Read);
                    Assert.Equal(status, error.ExitCode);
                    Assert.False(string.IsNullOrWhiteSpace(error.Message));
                    continue;
                }
                var report = Read();
                var outcome = report.Outcome;
                Assert.Equal(int.Parse(fields[1]), report.Version);
                Assert.Equal(status, report.ExitCode);
                Assert.Equal(name.EndsWith("-null-model") ? null : options.Model, report.Model);
                Assert.Equal(kind, outcome.Kind);
                Assert.Equal(kind == "matches", report.Matches);
                switch (kind)
                {
                    case "matches":
                        Assert.Equal((3, 3), (report.Matched, report.States));
                        break;
                    case "invariant":
                        Assert.Equal("State::small", outcome.Name);
                        Assert.Equal(4, outcome.Line);
                        break;
                    case "step_property":
                        Assert.Equal("State::steady", outcome.Name);
                        Assert.Equal(2, outcome.Line);
                        break;
                    case "diverges":
                        Assert.Equal((1, 2), (report.Matched, report.States));
                        Assert.Equal(2, outcome.Line);
                        Assert.Equal(name.EndsWith("-sample") ? 3 : 1, outcome.Misses.Count);
                        break;
                    case "coverage":
                        var errors = options.RequireAllActions
                            ? new[] { "actions covered 1/3: missing State::jump, State::drift" }
                            : new[] { "first", "second" };
                        Assert.Equal(errors, outcome.Errors);
                        Assert.Contains("coverage errors:", report.Summary());
                        break;
                    case "error":
                        Assert.Contains("State::nope", outcome.Message);
                        Assert.Contains("State::nope", report.Summary());
                        break;
                }
            }
            catch (Exception ex)
            {
                failures.Add($"{name}: {ex.Message}");
            }
        }
        if (failures.Count != 0) Assert.Fail(string.Join("\n", failures));
    }
}

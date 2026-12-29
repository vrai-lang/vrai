using Xunit;

namespace Spock.Trace.Tests;

public sealed class SpockTraceTestsMatrix
{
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

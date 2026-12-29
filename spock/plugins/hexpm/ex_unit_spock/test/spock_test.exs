defmodule SpockTest do
  use ExUnit.Case, async: true
  use Spock

  @spec_path Path.expand("../examples/stock_ledger/spec/stock_ledger.spock", __DIR__)

  defmodule Ledger do
    defstruct free: 0, held: 0

    def new(free) do
      l = %__MODULE__{free: free, held: 0}
      :telemetry.execute([:spock, :init], %{}, %{free: l.free, held: l.held})
      l
    end

    def reserve(%__MODULE__{free: f, held: h}) do
      l = %__MODULE__{free: f - 1, held: h + 1}
      :telemetry.execute([:spock, :step], %{}, %{action: "reserve", state: %{free: l.free, held: l.held}})
      l
    end

    def cancel(%__MODULE__{free: f, held: h}, drop_credit \\ false) do
      l = %__MODULE__{free: if(drop_credit, do: f, else: f + 1), held: h - 1}
      :telemetry.execute([:spock, :step], %{}, %{action: "cancel", state: %{free: l.free, held: l.held}})
      l
    end
  end

  defmodule LedgerServer do
    use GenServer

    def start_link(free), do: GenServer.start_link(__MODULE__, free)
    def reserve(pid), do: GenServer.call(pid, :reserve)
    def cancel(pid), do: GenServer.call(pid, :cancel)

    @impl true
    def init(free) do
      s = %{free: free, held: 0}
      :telemetry.execute([:ledger, :init], %{}, s)
      {:ok, s}
    end

    @impl true
    def handle_call(:reserve, _from, %{free: f, held: h}) do
      s = %{free: f - 1, held: h + 1}
      :telemetry.execute([:ledger, :reserve], %{}, s)
      {:reply, :ok, s}
    end

    def handle_call(:cancel, _from, %{free: f, held: h}) do
      s = %{free: f + 1, held: h - 1}
      :telemetry.execute([:ledger, :cancel], %{}, s)
      {:reply, :ok, s}
    end
  end

  @spock @spec_path, model: "conserved"
  test "one-line @spock verifies :telemetry with strict coverage defaults" do
    Ledger.new(2)
    |> Ledger.reserve()
    |> Ledger.cancel()
  end

  @spock @spec_path, model: "conserved", partial: true
  test "partial: true opts out of strict coverage defaults" do
    Ledger.new(2)
    |> Ledger.reserve()
  end

  @spock @spec_path,
    model: "conserved",
    telemetry: [[:ledger, :init], [:ledger, :reserve], [:ledger, :cancel]]
  test "domain :telemetry from start_supervised! GenServer works under async: true" do
    pid = start_supervised!({LedgerServer, 2})
    :ok = LedgerServer.reserve(pid)
    :ok = LedgerServer.cancel(pid)
  end

  @spock @spec_path, model: "conserved"
  test "Task.async child process events route to owning test via $callers" do
    l0 = Ledger.new(2)
    l1 = Task.async(fn -> Ledger.reserve(l0) end) |> Task.await()
    _l2 = Ledger.cancel(l1)
  end

  test "dropped credit diverges at line 3 (exit 14) and strict default catches partial trace (exit 16)" do
    buggy =
      Spock.new(%{free: 2, held: 0})
      |> Spock.step("reserve", %{free: 1, held: 1})
      |> Spock.step("cancel", %{free: 1, held: 0})

    assert {:ok, report} = Spock.check(buggy, @spec_path, model: "conserved")
    assert report.exit_code == 14
    assert report.outcome["kind"] == "diverges"
    assert report.outcome["line"] == 3

    assert_raise Spock.ConformanceError, fn ->
      Spock.assert_conforms(buggy, @spec_path, model: "conserved")
    end

    partial =
      Spock.new(%{free: 2, held: 0})
      |> Spock.step("reserve", %{free: 1, held: 1})

    err =
      assert_raise Spock.ConformanceError, fn ->
        Spock.assert_conforms(partial, @spec_path, model: "conserved")
      end

    assert err.report.exit_code == 16
  end

  test "lost_unit expect does not mask invariant violation (exit 12)" do
    buggy =
      Spock.new(%{free: 2, held: 0})
      |> Spock.step("reserve", %{free: 1, held: 1})
      |> Spock.step("cancel", %{free: 1, held: 0})

    assert {:ok, report} = Spock.check(buggy, @spec_path, model: "lost_unit")
    assert report.exit_code == 12
    assert report.outcome["kind"] == "invariant"
    assert report.outcome["line"] == 3
  end

  test "missing binary returns Spock.ProtocolError" do
    trace = Spock.new(%{free: 2, held: 0})

    assert {:error, %Spock.ProtocolError{}} =
             Spock.check(trace, @spec_path,
               model: "conserved",
               spock_bin: "/nonexistent/spock-binary"
             )
  end

  @spock @spec_path,
    model: "conserved",
    init: %{free: 2, held: 0},
    telemetry: [[:raw_app, :reserve], [:raw_app, :cancel]]
  test "init: seeds initial state and auto-sanitizes non-JSON telemetry metadata" do
    :telemetry.execute([:raw_app, :reserve], %{}, %{
      free: 1,
      held: 1,
      pid: self(),
      ref: make_ref(),
      conf: %URI{host: "ignored"}
    })

    :telemetry.execute([:raw_app, :cancel], %{}, %{
      free: 2,
      held: 0,
      pid: self()
    })
  end

  @spock @spec_path,
    model: "conserved",
    fields: false,
    telemetry: [[:conn, :start], [:conn, :reserve], [:conn, :cancel]]
  test "fields: false treats :start as :init and checks action-only telemetry protocols" do
    :telemetry.execute([:conn, :start], %{}, %{handler: __MODULE__, span: make_ref()})
    :telemetry.execute([:conn, :reserve], %{}, %{data: "ignored"})
    :telemetry.execute([:conn, :cancel], %{}, %{reason: :closed})
  end

  @spock @spec_path, model: "conserved", daemon: true
  test "daemon: true routes trace verification through spockd" do
    Ledger.new(2)
    |> Ledger.reserve()
    |> Ledger.cancel()
  end

  test "daemon: false forces local execution and builds --no-daemon flag" do
    trace =
      Spock.new(%{free: 2, held: 0})
      |> Spock.step("reserve", %{free: 1, held: 1})
      |> Spock.step("cancel", %{free: 2, held: 0})

    assert {:ok, report} = Spock.check(trace, @spec_path, model: "conserved", daemon: false)
    assert report.exit_code == 0
    assert report.outcome["kind"] == "matches"

    args_on = Spock.Runner.build_args("/tmp/a.spock", %{model: "m", daemon: true, socket: "/tmp/s.sock"})
    assert "--daemon" in args_on
    assert "--socket" in args_on

    args_off = Spock.Runner.build_args("/tmp/a.spock", %{model: "m", daemon: false})
    assert "--no-daemon" in args_off
  end
end

defmodule Spock.RunnerTest do
  use ExUnit.Case, async: true

  @fixture Path.expand("../../gleeunit_spock/test/trace_fixture.sh", __DIR__)
  @max_count 18_446_744_073_709_551_615

  defp check(version, outcome, status, model \\ "checked", counts \\ %{}) do
    report = JSON.encode!(Map.merge(counts, %{version: version, model: model, outcome: outcome}))
    opts = %{model: "checked", spock_bin: @fixture, daemon: false}
    Spock.Runner.check("#{status}\n#{report}", "example.spock", opts)
  end

  test "defaults omitted counts to zero and preserves unsigned counts" do
    for version <- 1..3 do
      assert {:ok, %{states: 0, matched: 0, most: 0, generated: 0}} =
               check(version, %{kind: "matches"}, 0)

      for value <- [0, @max_count] do
        counts = %{states: value, matched: value, most: value, generated: value}
        assert {:ok, report} = check(version, %{kind: "matches"}, 0, "checked", counts)
        assert Map.take(report, Map.keys(counts)) === counts
        assert :spock_runner.matches(report)
      end
    end
  end

  for version <- 1..3,
      field <- [:states, :matched, :most, :generated],
      value <- [true, false, -1, @max_count + 1, 1.0, 1.5, "1", [], %{}, nil] do
    test "rejects #{field} = #{inspect(value)} on a v#{version} matching trace" do
      counts = %{unquote(field) => unquote(Macro.escape(value))}

      assert {:error, {:protocol_error, _}} =
               check(unquote(version), %{kind: "matches"}, 0, "checked", counts)
    end
  end

  test "exit and model mismatches take precedence over malformed counts" do
    assert {:error, {:protocol_error, {:exit_mismatch, 14, "matches", 0}}} =
             check(3, %{kind: "matches"}, 14, "other", %{states: nil})

    assert {:error, {:protocol_error, {:model_mismatch, "other", "checked"}}} =
             check(3, %{kind: "matches"}, 0, "other", %{states: nil})
  end

  test "checker error causes must be strings or null when present" do
    for version <- 1..3 do
      error = %{kind: "error", message: "bad spec"}

      for cause <- [nil, "", "unknown"] do
        assert {:ok, %{exit_code: 150}} = check(version, Map.put(error, :cause, cause), 150, nil)
      end

      for cause <- [true, 1, [], %{}] do
        assert {:error, {:protocol_error, _}} =
                 check(version, Map.put(error, :cause, cause), 150, nil)
      end
    end
  end

  test "preserves versions, ordered gate errors and ordinary checker errors" do
    for version <- 1..3 do
      for kind <- ["gate_failed", "coverage"] do
        assert {:ok, %{version: ^version, exit_code: 16, outcome: outcome} = report} =
                 check(version, %{kind: kind, errors: ["second", "first"]}, 16)

        assert %{"kind" => "coverage", "errors" => ["second", "first"]} = outcome
        assert :spock_runner.summary(report) =~ "    - second\n    - first"
        refute :spock_runner.matches(report)
      end

      assert {:ok, %{version: ^version, exit_code: 150, model: nil}} =
               check(version, %{kind: "error", message: "more than one"}, 150, nil)
    end
  end

  test "rejects malformed or contradictory reports through the protocol channel" do
    match = %{kind: "matches"}

    for version <- [nil, true, false, "1", 0, -1, 4, 1.0, 2.5, [], %{}] do
      assert {:error, {:protocol_error, _}} = check(version, match, 0)
    end

    for {outcome, status} <- [
          {match, 150},
          {%{kind: ["matches"]}, 0},
          {%{kind: "error"}, 150},
          {%{kind: "error", message: 1}, 150},
          {%{kind: "error", message: "limit", cause: "budget"}, 150},
          {%{kind: "error", message: "limit", cause: "budget"}, 20},
          {%{kind: "matches", cause: "budget"}, 0},
          {%{kind: "coverage", errors: []}, 16},
          {%{kind: "gate_failed", errors: ["a", 2]}, 16}
        ] do
      assert {:error, {:protocol_error, _}} = check(1, outcome, status)
    end

    assert {:error, {:protocol_error, _}} = check(1, match, 0, "other")
  end
end

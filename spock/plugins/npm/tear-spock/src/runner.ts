import { spawn, spawnSync } from "node:child_process";
import { isAbsolute, resolve } from "node:path";
import { findSpockBinary } from "./binary.js";
import { normalizeTraceInput } from "./trace.js";
import type {
  CheckTraceOptions,
  SpockStep,
  TearFailurePayload,
  TraceInput,
  TraceOutcome,
  TraceReport,
} from "./types.js";

const DEFAULT_TIMEOUT_MS = 15_000;

const EXPECTED_OUTCOME_BY_EXIT: Readonly<Record<number, TraceOutcome["kind"]>> = {
  0: "matches",
  12: "invariant",
  13: "step_property",
  14: "diverges",
  16: "coverage",
  2: "error", // Tear also accepts ordinary CLI errors on exit 2.
  150: "error",
};

function resolvePath(path: string, rootDir?: string | undefined): string {
  return isAbsolute(path) ? path : resolve(rootDir ?? process.cwd(), path);
}

function buildTraceArgs(options: CheckTraceOptions): { specPath: string; args: string[] } {
  const specPath = resolvePath(options.spec, options.rootDir);
  const args = ["trace", specPath, "-", "--json"];
  if (options.model !== undefined) {
    args.push("--model", options.model);
  }
  if (options.maxStates !== undefined) {
    args.push("--max-states", String(options.maxStates));
  }
  if (options.root !== undefined) {
    args.push("--root", resolvePath(options.root, options.rootDir));
  }
  if (options.requireAllActions) {
    args.push("--require-all-actions");
  }
  if (options.requireActions !== undefined && options.requireActions.length > 0) {
    args.push("--require-actions", options.requireActions.join(","));
  }
  if (options.requireAllFields) {
    args.push("--require-all-fields");
  }
  if (options.requireFields !== undefined && options.requireFields.length > 0) {
    args.push("--require-fields", options.requireFields.join(","));
  }
  if (options.maxStutters !== undefined && options.maxStutters !== null) {
    args.push("--max-stutters", String(options.maxStutters));
  }
  if (options.daemon === true) {
    args.push("--daemon");
  } else if (options.daemon === false) {
    args.push("--no-daemon");
  }
  if (options.socket !== undefined) {
    args.push("--socket", options.socket);
  }
  return { specPath, args };
}

function makeErrorReport(spec: string, model: string | null, message: string): TraceReport {
  return {
    version: 1,
    spec,
    model,
    trace: "-",
    outcome: { kind: "error", message, line: null, location: null },
    states: 0,
    matched: 0,
    most: 0,
    generated: 0,
    seconds: 0,
    behavior: [],
  };
}

function stringList(value: unknown): value is string[] {
  return Array.isArray(value) && value.every((item) => typeof item === "string");
}

const REPORT_COUNTS = ["states", "matched", "most", "generated"];

function unsignedCount(token: string): boolean {
  return /^\d{1,20}$/.test(token) && BigInt(token) <= 0xffff_ffff_ffff_ffffn;
}

// Older Node versions discard number tokens. After JSON.parse validates the input,
// mask non-u64 numbers in a validation copy, leaving strings and the actual report intact.
function legacyCounts(stdout: string): Record<string, unknown> & { coverage?: { stutters?: unknown } } {
  const tokens = /"(?:[^"\\]|\\.)*"|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?/g;
  return JSON.parse(stdout.replace(tokens, token => token.startsWith('"') || unsignedCount(token) ? token : "null"));
}

function parseReport(
  stdout: string,
  stderr: string,
  exitCode: number,
  spec: string,
  model: string | null,
): TraceReport {
  const invalid = (reason: string): TraceReport =>
    makeErrorReport(spec, model, `spock trace protocol error (exit ${exitCode}): ${reason}`);

  // Node versions with reviver source text can distinguish 1 from 1.0 or 1e0.
  // Only the report's own version matters, not keys in user states.
  const nonIntegerVersions = new WeakSet<object>();
  const invalidCounts = new WeakMap<object, string>();
  const invalidStutters = new WeakSet<object>();
  let needsTokens = false;
  let report: Omit<TraceReport, "outcome"> & {
    outcome: (TraceOutcome | { kind: "gate_failed"; errors: string[] }) & { cause?: unknown };
  };
  try {
    report = JSON.parse(stdout, function (
      this: object, key: string, value: unknown, context?: { source?: string },
    ) {
      if (
        key === "version" && typeof value === "number" &&
        context?.source !== undefined && context.source !== String(value)
      ) {
        nonIntegerVersions.add(this);
      }
      if (REPORT_COUNTS.includes(key) || key === "stutters") {
        const source = context?.source;
        if (typeof value === "number" && source === undefined) {
          needsTokens = true;
        } else if (source === undefined || !unsignedCount(source)) {
          if (key === "stutters") invalidStutters.add(this);
          else invalidCounts.set(this, key);
        }
      }
      return value;
    });
  } catch {
    return invalid(stderr.trim() || "expected a JSON report");
  }
  if (!report || typeof report !== "object" || Array.isArray(report)) {
    return invalid("expected a report object");
  }
  const { version, outcome, coverage } = report;
  if ((version !== 1 && version !== 2 && version !== 3) || nonIntegerVersions.has(report)) {
    return invalid("expected trace version 1, 2 or 3");
  }
  if (!outcome || typeof outcome.kind !== "string") {
    return invalid("missing or invalid outcome.kind");
  }
  // Only the report and coverage own counters. User states may reuse their names.
  let badCount = invalidCounts.get(report);
  let badStutters = coverage && invalidStutters.has(coverage);
  if (needsTokens) {
    const counts = legacyCounts(stdout);
    badCount = REPORT_COUNTS.find(key => counts[key] !== undefined && typeof counts[key] !== "number");
    badStutters = counts.coverage?.stutters !== undefined && typeof counts.coverage.stutters !== "number";
  }
  if (badCount || badStutters) return invalid(`expected unsigned count for ${badCount ?? "coverage.stutters"}`);
  const normalized: TraceOutcome =
    outcome.kind === "gate_failed" ? { ...outcome, kind: "coverage" } : outcome;
  if (outcome.cause === "budget") {
    return invalid("unsupported budget outcome");
  }
  if (EXPECTED_OUTCOME_BY_EXIT[exitCode] !== normalized.kind) {
    return invalid(`unexpected outcome "${normalized.kind}" for this exit code`);
  }
  if (normalized.kind === "error") {
    if (typeof normalized.message !== "string") return invalid("expected error.message string");
    if (outcome.cause != null && typeof outcome.cause !== "string") return invalid("invalid error.cause");
  } else if (model !== null && report.model !== model) {
    return invalid(`expected model "${model}"`);
  }
  if (normalized.kind === "coverage" && (!stringList(normalized.errors) || !normalized.errors.length)) {
    return invalid("expected nonempty coverage.errors list of strings");
  }
  if (normalized.kind === "matches" && coverage !== undefined) {
    if (
      !coverage || !Number.isSafeInteger(coverage.stutters) || coverage.stutters < 0 ||
      ![coverage.actions, coverage.leaf_actions, coverage.missing_actions,
        coverage.observed_fields, coverage.spec_fields, coverage.missing_fields].every(stringList)
    ) {
      return invalid("invalid coverage summary");
    }
  }
  return { ...report, outcome: normalized };
}

function formatBehavior(steps: readonly SpockStep[], failLine: number, tag: string): string {
  if (steps.length === 0) return "";
  const lines: string[] = ["", "  trace:"];
  let hasFail = false;
  for (let i = 0; i < steps.length; i += 1) {
    const s = steps[i]!;
    const ln = s.line ?? i + 1;
    const act = s.action ?? "init";
    const paddedLine = String(ln).padStart(2, " ");
    const paddedAct = act.padEnd(18, " ");
    let marker = "";
    if (ln === failLine) {
      hasFail = true;
      marker = `  <-- ${tag}`;
    }
    lines.push(`    ${paddedLine}  ${paddedAct} ${JSON.stringify(s.state)}${marker}`);
  }
  if (failLine > 0 && !hasFail) {
    lines.push(`    ${String(failLine).padStart(2, " ")}  x ${tag}`);
  }
  return lines.join("\n");
}

function formatConformanceMessage(report: TraceReport): string {
  const modelSuffix = report.model ? ` (model ${report.model})` : "";
  const o = report.outcome;
  switch (o.kind) {
    case "matches":
      return `spock trace matched ${report.matched}/${report.states} line(s) against ${report.spec}${modelSuffix}`;
    case "diverges": {
      const parts: string[] = [
        `spock trace diverged at line ${o.line} against ${report.spec}${modelSuffix} (${report.matched}/${report.states} state(s) matched, at most ${report.most} candidate state(s))`,
      ];
      if (o.misses !== undefined && o.misses.length > 0) {
        const whyLines: string[] = ["", "  why:"];
        for (const miss of o.misses.slice(0, 5)) {
          if (miss.why.kind === "differs") {
            const act = miss.why.step?.action ?? "init";
            const diffs = miss.why.differences
              .map(
                (d) =>
                  `${d.path}: spec expects ${JSON.stringify(d.spec)}, observed ${JSON.stringify(d.seen)}`,
              )
              .join(", ");
            whyLines.push(`    ${act} -> ${diffs}`);
          } else if (miss.why.kind === "not_enabled") {
            const from = miss.from?.action ?? "init";
            whyLines.push(`    action is not enabled after ${from}`);
          } else if (miss.why.kind === "arguments") {
            whyLines.push(
              `    action enabled only with arguments: ${JSON.stringify(miss.why.arguments)}`,
            );
          }
        }
        parts.push(whyLines.join("\n"));
      }
      const traceBlock = formatBehavior(report.behavior, o.line, "diverges here");
      if (traceBlock) parts.push(traceBlock);
      return parts.join("\n");
    }
    case "invariant": {
      const header = `spock invariant "${o.name}" violated at trace line ${o.line} against ${report.spec}${modelSuffix} (${report.matched}/${report.states} state(s))`;
      const traceBlock = formatBehavior(report.behavior, o.line, "invariant violated");
      return traceBlock ? `${header}\n${traceBlock}` : header;
    }
    case "step_property": {
      const header = `spock step property "${o.name}" violated at trace line ${o.line} against ${report.spec}${modelSuffix} (${report.matched}/${report.states} state(s))`;
      const traceBlock = formatBehavior(report.behavior, o.line, "step property violated");
      return traceBlock ? `${header}\n${traceBlock}` : header;
    }
    case "coverage": {
      const header = `spock coverage condition failed${o.line != null ? ` at line ${o.line}` : ""} against ${report.spec}${modelSuffix}${o.message ? `: ${o.message}` : ""}`;
      const bullets = o.errors.map((e) => `    - ${e}`).join("\n");
      return `${header}\n\n  coverage errors:\n${bullets}`;
    }
    case "error":
      return `spock trace error against ${report.spec}${modelSuffix}${o.line != null ? ` (line ${o.line})` : ""}: ${o.message}`;
  }
}

function parseNdjsonLine(ndjson: string, lineNumber: number): unknown {
  const lines = ndjson.split("\n").filter((l) => l.length > 0);
  const raw = lines[lineNumber - 1];
  if (raw === undefined) return undefined;
  try {
    return JSON.parse(raw);
  } catch {
    return raw;
  }
}

function toTearFailure(report: TraceReport, ndjson: string): TearFailurePayload | undefined {
  const o = report.outcome;
  if (o.kind === "matches" || o.kind === "error") {
    return undefined;
  }
  const message = formatConformanceMessage(report);
  const lineNum = "line" in o && typeof o.line === "number" ? o.line : undefined;
  const observed = lineNum !== undefined ? parseNdjsonLine(ndjson, lineNum) : undefined;
  const name =
    o.kind === "invariant"
      ? `spock.invariant.${o.name}`
      : o.kind === "step_property"
        ? `spock.step_property.${o.name}`
        : `spock.${o.kind}`;
  return {
    name,
    message,
    ...(observed !== undefined ? { observed } : {}),
  };
}

/**
 * Error thrown when a trace violates a `.spock` specification or `spock trace` fails to run.
 *
 * On conformance failures (`diverges`, `invariant`, `step_property`, `coverage`), attaches a
 * Tear-compatible `failure` payload so `@anomaly/tear` classifies it as an `"assert"` failure
 * and shrinks the failing trial to the minimal sequence of steps.
 *
 * On setup/CLI errors (`error`, missing binary, invalid spec), `failure` is omitted so Tear
 * classifies it as a `"defect"` rather than blaming the system under test.
 */
export class SpockConformanceError extends Error {
  readonly report: TraceReport;
  readonly exitCode: number;
  readonly ndjson: string;
  readonly failure?: TearFailurePayload | undefined;

  constructor(report: TraceReport, exitCode: number, ndjson: string) {
    super(formatConformanceMessage(report));
    this.name = "SpockConformanceError";
    this.report = report;
    this.exitCode = exitCode;
    this.ndjson = ndjson;
    const failure = toTearFailure(report, ndjson);
    if (failure !== undefined) {
      this.failure = failure;
    }
  }
}

function spawnAsync(
  bin: string,
  args: readonly string[],
  input: string,
  timeoutMs: number,
): Promise<{ status: number; stdout: string; stderr: string }> {
  return new Promise((resolvePromise, reject) => {
    const child = spawn(bin, [...args], { stdio: ["pipe", "pipe", "pipe"] });
    const stdoutChunks: Buffer[] = [];
    const stderrChunks: Buffer[] = [];
    let settled = false;

    const timer = setTimeout(() => {
      if (settled) return;
      settled = true;
      child.kill("SIGKILL");
      reject(new Error(`spock trace timed out after ${timeoutMs} ms`));
    }, timeoutMs);

    child.stdout.on("data", (chunk: Buffer) => stdoutChunks.push(chunk));
    child.stderr.on("data", (chunk: Buffer) => stderrChunks.push(chunk));
    child.on("error", (err) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      reject(err);
    });
    child.on("close", (code) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolvePromise({
        status: code ?? 150,
        stdout: Buffer.concat(stdoutChunks).toString("utf8"),
        stderr: Buffer.concat(stderrChunks).toString("utf8"),
      });
    });

    child.stdin.end(input, "utf8");
  });
}

/** Result of running `spock trace` on a trace input. */
export type CheckTraceResult = Readonly<{
  report: TraceReport;
  exitCode: number;
  ndjson: string;
}>;

/** Run `spock trace SPEC - --json` asynchronously and return the parsed `TraceReport`. */
export async function checkTrace(
  input: TraceInput,
  options: CheckTraceOptions,
): Promise<CheckTraceResult> {
  const ndjson = normalizeTraceInput(input);
  const { specPath, args } = buildTraceArgs(options);
  const bin = findSpockBinary({ spockBin: options.spockBin, rootDir: options.rootDir });
  if (bin === null) {
    return {
      report: makeErrorReport(
        specPath,
        options.model ?? null,
        "could not locate the `spock` binary (set options.spockBin, SPOCK_BIN, install spock-cli, or add `spock` to PATH)",
      ),
      exitCode: 150,
      ndjson,
    };
  }
  const timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
  const res = await spawnAsync(bin, args, ndjson, timeoutMs);
  const report = parseReport(res.stdout, res.stderr, res.status, specPath, options.model ?? null);
  return { report, exitCode: res.status, ndjson };
}

/** Run `spock trace SPEC - --json` synchronously (ideal for synchronous `@anomaly/tear/pbt` properties). */
export function checkTraceSync(input: TraceInput, options: CheckTraceOptions): CheckTraceResult {
  const ndjson = normalizeTraceInput(input);
  const { specPath, args } = buildTraceArgs(options);
  const bin = findSpockBinary({ spockBin: options.spockBin, rootDir: options.rootDir });
  if (bin === null) {
    return {
      report: makeErrorReport(
        specPath,
        options.model ?? null,
        "could not locate the `spock` binary (set options.spockBin, SPOCK_BIN, install spock-cli, or add `spock` to PATH)",
      ),
      exitCode: 150,
      ndjson,
    };
  }
  const timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
  const res = spawnSync(bin, args, {
    input: ndjson,
    encoding: "utf8",
    timeout: timeoutMs,
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.error) {
    return {
      report: makeErrorReport(specPath, options.model ?? null, res.error.message),
      exitCode: 150,
      ndjson,
    };
  }
  const exitCode = res.status ?? 150;
  const report = parseReport(
    res.stdout ?? "",
    res.stderr ?? "",
    exitCode,
    specPath,
    options.model ?? null,
  );
  return { report, exitCode, ndjson };
}

/**
 * Validate `input` against a `.spock` specification asynchronously, throwing `SpockConformanceError`
 * if the trace does not match or if `spock trace` returns an error.
 */
export async function assertConforms(
  input: TraceInput,
  options: CheckTraceOptions,
): Promise<TraceReport> {
  const result = await checkTrace(input, options);
  if (result.exitCode !== 0 || result.report.outcome.kind !== "matches") {
    throw new SpockConformanceError(result.report, result.exitCode, result.ndjson);
  }
  return result.report;
}

/**
 * Validate `input` against a `.spock` specification synchronously, throwing `SpockConformanceError`
 * if the trace does not match or if `spock trace` returns an error.
 */
export function assertConformsSync(input: TraceInput, options: CheckTraceOptions): TraceReport {
  const result = checkTraceSync(input, options);
  if (result.exitCode !== 0 || result.report.outcome.kind !== "matches") {
    throw new SpockConformanceError(result.report, result.exitCode, result.ndjson);
  }
  return result.report;
}

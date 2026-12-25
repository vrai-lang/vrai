import V11FloatOcp
import V11FloatWire

/-! Evaluate requests, one a line, for the comparison with Rust. See `run.py`. -/

open F0.V11 F0.V11.Ieee

instance : Inhabited Width := ⟨.f64⟩

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def widths : List Width := [.f8, .f16, .f32, .f64]

def width (s : String) : Width :=
  match widths.find? fun w => toString w.bits == s with | some w => w | none => panic! s

def ofHex (s : String) : Nat := s.foldl (fun n c =>
  16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

/-- The operations by their constructors, and a cast by its target. -/
def ops : List (String × Ieee.Op) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("div", .div), ("rem", .rem), ("neg", .neg), ("abs", .abs),
   ("min", .min), ("max", .max), ("floor", .floor), ("ceil", .ceil), ("round", .round), ("trunc", .trunc),
   ("sqrt", .sqrt), ("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le), ("gt", .gt), ("ge", .ge),
   ("totalEq", .totalEq), ("isNaN", .isNaN), ("isInfinite", .isInfinite), ("isFinite", .isFinite),
   ("toBits", .toBits), ("fromBits", .fromBits), ("fromInt", .fromInt), ("toInt", .toInt), ("nan", .nan),
   ("inf", .inf), ("negInf", .negInf)] ++ widths.map fun w => (s!"to{w.bits}", .cast w)

def showVal : Val → String
  | .float _ b | .bits _ b => hex b
  | .int z => toString z
  | .bool b => toString b

def showOut : Out → String
  | .val v => showVal v
  | .fault .notFinite => "not finite"
  | .fault .range => "out of range"
  | .gap _ => "unknown"

/-- Arguments of the kinds that the operation takes. Rust makes a float of any bits, and so does this. -/
def argument : Kind → String → Val
  | .float w, s => .float w (ofBits w (ofHex s))
  | .bits n, s => .bits n (ofHex s)
  | .int, s => .int s.toInt!
  | .bool, s => .bool (s == "true")

def answer (line : String) : String :=
  match line.splitOn "\t" with
  | ["lit", want, raw] =>
    match literal (if want == "-" then none else some (width want)) raw with
    | .ok (w, b) => s!"{w.bits} {hex b}"
    | .error _ => "error"
  -- A sign and a literal, which only a trace has in one token.
  | ["signed", _, raw] =>
    match literal none (raw.drop 1).toString with
    | .ok (w, b) => s!"{w.bits} {hex (neg w b)}"
    | .error _ => "error"
  | ["json", w, text] =>
    match Lean.Json.parse text >>= readFloat (width w) with
    | .ok b => hex b
    | .error e => e
  | ["order", w, a, b] =>
    let w := width w
    match V.cmp (toV w (ofBits w (ofHex a))) (toV w (ofBits w (ofHex b))) with | .lt => "lt" | .eq => "eq" | .gt => "gt"
  | ["isZero", w, a] => toString (isZero (width w) (ofHex a))
  | op :: w :: as =>
    let w := width w
    match ops.lookup op with
    | some o =>
      let kinds := o.takes w
      if kinds.length == as.length then showOut (eval w o (List.zipWith argument kinds as)) else "unknown"
    | none => "unknown"
  | _ => "unknown"

/-- The rows of the kernel's tables, each with its written result. -/
def rows : List String :=
  (table ++ opTable ++ f8Table).filterMap fun r =>
    match ops.find? fun x => decide (x.2 = r.op) with
    | some (name, _) =>
      some s!"{"\t".intercalate (name :: toString r.width.bits :: r.args.map showVal)}|{showOut r.want}"
    | none => some "unknown|"

def lits : List String :=
  (literals ++ f8Literals).map fun l =>
    let want := match l.want with | none => "-" | some w => toString w.bits
    let out := match l.out with | .ok (w, b) => s!"{w.bits} {hex b}" | .error _ => "error"
    s!"lit\t{want}\t{l.raw}|{out}"

def main : List String → IO Unit
  | ["tables"] => for r in rows ++ lits do IO.println r
  | ["drift"] => do
    for s in run .both 10 .init do IO.println s!"both {s.steps} {hex s.sum} {hex s.gain}"
    for s in run .unclamped 12 .init do IO.println s!"unclamped {s.steps} {hex s.sum} {hex s.gain}"
  | [requests, results] => do
    let out ← IO.FS.Handle.mk results .write
    for line in ← IO.FS.lines requests do out.putStrLn (answer line)
  | _ => throw (IO.userError "tables, drift, or a file of requests and one for results")

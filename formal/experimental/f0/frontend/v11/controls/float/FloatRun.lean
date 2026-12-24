import V11FloatVectors
import V11FloatWire

/-! Evaluate requests, one a line, for the comparison with Rust. See `run.py`. -/

open F0.V11 F0.V11.Ieee

instance : Inhabited Width := ⟨.f64⟩

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def width (s : String) : Width := match s with | "16" => .f16 | "32" => .f32 | "64" => .f64 | _ => panic! s

def ofHex (s : String) : Nat := s.foldl (fun n c =>
  16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

def answer (line : String) : String :=
  match line.splitOn "\t" with
  | ["lit", want, raw] =>
    match literal (if want == "-" then none else some (width want)) raw with
    | .ok (w, b) => s!"{w.bits} {hex b}"
    | .error _ => "error"
  | ["json", w, text] =>
    match Lean.Json.parse text >>= readFloat (width w) with
    | .ok b => hex b
    | .error e => e
  | op :: w :: as =>
    let w := width w
    match op, as.map ofHex with
    | "add", [a, b] => hex (add w a b)
    | "sub", [a, b] => hex (sub w a b)
    | "mul", [a, b] => hex (mul w a b)
    | "neg", [a] => hex (neg w a)
    | "eq", [a, b] => toString (eq w a b)
    | "ne", [a, b] => toString (ne w a b)
    | "lt", [a, b] => toString (lt w a b)
    | "le", [a, b] => toString (le w a b)
    | "gt", [a, b] => toString (gt w a b)
    | "ge", [a, b] => toString (ge w a b)
    | "isNaN", [a] => toString (isNaN w a)
    | "isInfinite", [a] => toString (isInf w a)
    | "isFinite", [a] => toString (isFinite w a)
    | "isZero", [a] => toString (isZero w a)
    | "bits", [a] => hex (ofBits w a)
    | "order", [a, b] => match V.cmp (toV w a) (toV w b) with | .lt => "lt" | .eq => "eq" | .gt => "gt"
    | "to16", [a] => hex (convert w .f16 a)
    | "to32", [a] => hex (convert w .f32 a)
    | "to64", [a] => hex (convert w .f64 a)
    | _, _ => "unknown"
  | _ => "unknown"

/-- The rows of the kernel's tables, each with its written result. -/
def rows : List String :=
  table.filterMap fun r =>
    let name := ((reprStr r.op).splitOn ".").getLast!
    let line := "\t".intercalate (name :: toString r.width.bits :: r.args.map hex)
    match r.args, r.want with
    | [], _ | _, .gap _ => none
    | _, .float b => some s!"{line}|{hex b}"
    | _, .bool b => some s!"{line}|{b}"

def lits : List String :=
  literals.map fun l =>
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

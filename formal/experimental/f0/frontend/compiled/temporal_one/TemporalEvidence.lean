import V11TemporalCert

/-! A bounded internal encoding of a state cover and a temporal proof.
There is no field for a model, occurrence, formula, condition or verdict. -/
namespace F0.V11.Compiled.Temporal

structure Evidence where
  states : Tree
  cert : Proof

def maxBytes : Nat := 65536
def maxLength : Nat := 4096
def maxDepth : Nat := 64
def maxUnits : Nat := 32768
def maxDigits : Nat := 37

structure Cursor where
  bytes : ByteArray
  pos : Nat
  left : Nat

abbrev Parse (α : Type) := Cursor → Except String (α × Cursor)

-- One shared allowance for all fields. Charge each octet (including every
-- constructor tag) before use, and each list spine before reading its payload.
def octet (c : Cursor) : Except String (Nat × Cursor) :=
  if h : c.pos < c.bytes.size then
    if c.left == 0 then .error "allocation" else
    .ok (c.bytes[c.pos].toNat, { c with pos := c.pos + 1, left := c.left - 1 })
  else .error "truncated"

-- Canonical unsigned base 128, low digit first. V includes wide numeric tags.
def number : Nat → Cursor → Except String (Nat × Cursor)
  | 0, _ => .error "integer width"
  | fuel + 1, c => do
    let (b, c) ← octet c
    if b < 128 then return (b, c)
    let (hi, c) ← number fuel c
    if hi == 0 then throw "noncanonical"
    return (b - 128 + 128 * hi, c)

def many {α : Type} (one : Parse α) : Nat → Cursor → List α → Except String (List α × Cursor)
  | 0, c, xs => .ok (xs.reverse, c)
  | n + 1, c, xs =>
    match one c with
    | .error e => .error e
    | .ok (x, rest) => many one n rest (x :: xs)

def vectorOf {α : Type} (one : Parse α) (c : Cursor) : Except String (List α × Cursor) := do
  let (n, c) ← number maxDigits c
  if n > maxLength then throw "length"
  if n > c.bytes.size - c.pos then throw "truncated"
  if 2 * n > c.left then throw "allocation"
  many one n { c with left := c.left - 2 * n } []

def value : Nat → Cursor → Except String (V × Cursor)
  | 0, _ => .error "value depth"
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.bool false, c)
    | 1 => return (.bool true, c)
    | 2 | 3 =>
      let (z, c) ← number maxDigits c
      return (.int (if tag == 2 then .ofNat z else .negSucc z), c)
    | 4 =>
      let (k, c) ← number maxDigits c
      let (vs, c) ← vectorOf (fun cur => value fuel cur) c
      return (.con k vs, c)
    | 5 =>
      let (vs, c) ← vectorOf (fun cur => value fuel cur) c
      return (.list vs, c)
    | _ => throw "value tag"

def tree : Nat → Cursor → Except String (Tree × Cursor)
  | 0, _ => .error "tree depth"
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.leaf, c)
    | 1 =>
      let (l, c) ← tree fuel c
      let (v, c) ← value maxDepth c
      let (r, c) ← tree fuel c
      return (.node l v r, c)
    | _ => throw "tree tag"

def table {α : Type} (one : Parse α) : Nat → Cursor → Except String (Map α × Cursor)
  | 0, _ => .error "map depth"
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.leaf, c)
    | 1 =>
      let (l, c) ← table one fuel c
      let (v, c) ← value maxDepth c
      let (a, c) ← one c
      let (r, c) ← table one fuel c
      return (.node l v a r, c)
    | _ => throw "map tag"

def way : Parse Way := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let (stem, c) ← vectorOf (value maxDepth) c
    let (head, c) ← value maxDepth c
    let (tail, c) ← vectorOf (value maxDepth) c
    return (.loop ⟨stem, head, tail⟩, c)
  | 1 =>
    let (n, c) ← number maxDigits c
    let (v, c) ← value maxDepth c
    return (.step n v, c)
  | _ => throw "way tag"

def bit : Parse Bool := fun c => do
  let (b, c) ← octet c
  if b > 1 then throw "bit"
  return (b == 1, c)

def row : Parse (List Bool × Nat) := fun c => do
  let (bs, c) ← vectorOf bit c
  let (i, c) ← number maxDigits c
  return ((bs, i), c)

def arc : Parse Arc := fun c => do
  let (src, c) ← number maxDigits c
  let (dst, c) ← number maxDigits c
  let (marks, c) ← vectorOf (number maxDigits) c
  return (⟨src, dst, marks⟩, c)

def emptyCert : Nat → Cursor → Except String (F0.V11.Empty × Cursor)
  | 0, _ => .error "empty depth"
  | fuel + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.done, c)
    | 1 =>
      let (i, c) ← number maxDigits c
      return (.often i, c)
    | 2 =>
      let (i, c) ← number maxDigits c
      let (t, c) ← number maxDigits c
      let (rest, c) ← emptyCert fuel c
      return (.strong i t rest, c)
    | 3 =>
      let (n, c) ← number maxDigits c
      let (low, c) ← emptyCert fuel c
      let (high, c) ← emptyCert fuel c
      return (.split n low high, c)
    | _ => throw "empty tag"

def decode (bytes : ByteArray) : Except String Evidence := do
  if bytes.size > maxBytes then throw "bytes"
  let (states, c) ← tree maxDepth ⟨bytes, 0, maxUnits⟩
  let (ways, c) ← table way maxDepth c
  let (nodes, c) ← table (vectorOf row) maxDepth c
  let (arcs, c) ← vectorOf arc c
  let (dead, c) ← emptyCert maxDepth c
  if c.pos != bytes.size then throw "trailing"
  return ⟨states, ways, nodes, arcs, dead⟩

end F0.V11.Compiled.Temporal

import Lean

/- FIPS 180-4 SHA-256 over bytes. Used only for report identity in the
trusted reader. The proof and its axioms must be checked separately. -/
namespace Portable

private def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rotate (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))

private def block (input : ByteArray) (offset : Nat) (state : Array UInt32) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [0:16] do
    let j := offset + 4*i
    w := w.push ((input[j]!.toUInt32 <<< 24) ||| (input[j+1]!.toUInt32 <<< 16) |||
      (input[j+2]!.toUInt32 <<< 8) ||| input[j+3]!.toUInt32)
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
    let t := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + s + w[i-7]! + t)
  let mut v := state
  for i in [0:64] do
    let a := v[0]!
    let b := v[1]!
    let c := v[2]!
    let e := v[4]!
    let f := v[5]!
    let g := v[6]!
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t := v[7]! + (rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25) + ch + constants[i]! + w[i]!
    let u := (rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22) + maj
    v := #[t+u, a, b, c, v[3]!+t, e, f, g]
  return state.zipWith (· + ·) v

def sha256 (bytes : ByteArray) : String := Id.run do
  let mut data := bytes.push 0x80
  for _ in [0:(119 - bytes.size % 64) % 64] do
    data := data.push 0
  for i in [0:8] do
    data := data.push ((bytes.size * 8) >>> (8*(7-i))).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
    0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  for i in [0:data.size / 64] do
    h := block data (64*i) h
  return String.join (h.toList.map fun x => x.toBitVec.toHex.toLower)

#guard sha256 "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256 "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

end Portable

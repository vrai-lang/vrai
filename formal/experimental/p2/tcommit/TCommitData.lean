import TCommitStatement
import SpockIR.ValueJson

namespace F0029.RustSearch.TCommit.V1
open Lean (Json)
open SpockIR (arr nat decodeVal)

def decodeSubject (wire : String) (parent : CertifiedRun.Identity) : Except String Subject := do
  let raw ← Json.parse wire
  let tag ← raw.getObjValAs? String "contract"
  unless tag == contract do throw "crossed tcommit contract"
  let packet ← decodePayload (← raw.getObjVal? "packet")
  unless packet.id == parent do throw "crossed tcommit identity"
  let rows ← (← arr (← raw.getObjVal? "emissions")).mapM fun row => do
    let [s,es] ← arr row | throw "invalid row"
    let edges ← (← arr es).mapM fun edge => do
      let [i,j,k,v] ← arr edge | throw "invalid emission"
      pure (← nat i, ← nat j, ← decodeVal k, ← decodeVal v)
    pure (← decodeVal s, edges)
  return ⟨wire,parent,tag,packet,rows⟩

def readSubject : IO Subject := do
  let parent ← IO.ofExcept (Json.parse (← IO.FS.readFile "parent.json"))
  let expected ← IO.ofExcept (parent.getObjValAs? CertifiedRun.Identity "identity")
  IO.ofExcept (decodeSubject (← IO.FS.readFile "rust-run.json") expected)

elab "tcommitSubject%" : term => do return Lean.toExpr (← readSubject)
def initial : Subject := tcommitSubject%
end F0029.RustSearch.TCommit.V1

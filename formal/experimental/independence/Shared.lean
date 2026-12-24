import Observe

-- Recreate #550 at the inner conditional. The single-branch control
-- exercises the same corruption at the root. The Int layout wins.
def share : Independence.Recording := fun g st => Id.run do
  let some file := g.files.head? | return st
  let some (Surface.Item.impl d) := file.ast.items[1]? | return st
  let some f := d.items.head? | return st
  let Surface.Block.mk [] e _ := f.body | return st
  let sp := match e with
    | .mk (.if_ _ _ (some (.mk (.if_ ..) suffix))) _ => suffix
    | _ => e.sp
  let b := ("Box<Bool>::pick_value", 0, sp.lo, sp.hi)
  let i := ("Box<Int>::pick_value", 0, sp.lo, sp.hi)
  let some t := st.monoTy.get? i | return st
  if !st.monoTy.contains b then return st
  return { st with monoTy := (st.monoTy.erase b).erase i,
                   tyAt := st.tyAt.insert (0, sp.lo, sp.hi) t }

#eval Independence.run share

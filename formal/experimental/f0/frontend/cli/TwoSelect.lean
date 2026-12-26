import Report
import V11TwoSearch

/-! This file only proposes certificates. No proof may import it. -/
open F0.V11

run_cmd do
  let g ← Report.source
  let m ← Report.model
  let limit ← IO.FS.readFile "limit"
  unless limit.toNat?.isSome do throwError "invalid limit"
  -- Select by the source alone, before search. Never fall back from a failed
  -- family proof to a reading without that fairness.
  for (family, reader) in [(true, readFamilyTwo), (false, readTwo)] do
    if let .ok c := reader g m then
      if !c.judged.isEmpty then
        -- Account for the other declarations too, including questions the
        -- original receipt may already have answered.
        let slots := c.temporal.standings.map (occurrenceKey ·.1)
        IO.FS.writeFile "two.json" (Lean.toJson (family, slots)).compress
        let _ ← Search.searchTwo family ["graph.json", m, limit, "two-cert.json"]
        break

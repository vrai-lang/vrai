import V11AssumeQuote
import V11AssumeRules
import CanonicalQuote
import AssumeStatementV11

/-!
# Ways a value or a table past the budget could be missed

The models are those of `controls/assume/unbounded.spock`. In most, one number of 1000001 or one table of 4913 decides,
and it is the last one, so a rule that leaves out an end or a table would prove the wrong result. Each has the result
that the Rust engine finds, and `controls/assume/run.py` compares the two.
-/

namespace F0.V11.AssumeUnbounded
open AssumeStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "unbounded.json"

def doubles : AssumeContext := assume% "unbounded.json" "doubles"
def short : AssumeContext := assume% "unbounded.json" "short"
def lastFalse : AssumeContext := assume% "unbounded.json" "last_false"
def openEnd : AssumeContext := assume% "unbounded.json" "open_end"
def lastOverflows : AssumeContext := assume% "unbounded.json" "last_overflows"
def lastDivides : AssumeContext := assume% "unbounded.json" "last_divides"
def falseFirst : AssumeContext := assume% "unbounded.json" "false_first"
def faultFirst : AssumeContext := assume% "unbounded.json" "fault_first"
def noNumbers : AssumeContext := assume% "unbounded.json" "no_numbers"
def far : AssumeContext := assume% "unbounded.json" "far"
def farOverflows : AssumeContext := assume% "unbounded.json" "far_overflows"
def tables : AssumeContext := assume% "unbounded.json" "tables"
def tablesShort : AssumeContext := assume% "unbounded.json" "tables_short"
def tablesLast : AssumeContext := assume% "unbounded.json" "tables_last"
def tablesFirst : AssumeContext := assume% "unbounded.json" "tables_first"

theorem doublesBound : readA subject "doubles" = .ok doubles := kernel_rfl%
theorem shortBound : readA subject "short" = .ok short := kernel_rfl%
theorem lastFalseBound : readA subject "last_false" = .ok lastFalse := kernel_rfl%
theorem openEndBound : readA subject "open_end" = .ok openEnd := kernel_rfl%
theorem lastOverflowsBound : readA subject "last_overflows" = .ok lastOverflows := kernel_rfl%
theorem lastDividesBound : readA subject "last_divides" = .ok lastDivides := kernel_rfl%
theorem falseFirstBound : readA subject "false_first" = .ok falseFirst := kernel_rfl%
theorem faultFirstBound : readA subject "fault_first" = .ok faultFirst := kernel_rfl%
theorem noNumbersBound : readA subject "no_numbers" = .ok noNumbers := kernel_rfl%
theorem farBound : readA subject "far" = .ok far := kernel_rfl%
theorem farOverflowsBound : readA subject "far_overflows" = .ok farOverflows := kernel_rfl%
theorem tablesBound : readA subject "tables" = .ok tables := kernel_rfl%
theorem tablesShortBound : readA subject "tables_short" = .ok tablesShort := kernel_rfl%
theorem tablesLastBound : readA subject "tables_last" = .ok tablesLast := kernel_rfl%
theorem tablesFirstBound : readA subject "tables_first" = .ok tablesFirst := kernel_rfl%

/-! ## The evaluator has no result for them -/

theorem doubles_silent : SilentA subject "doubles" :=
  silent_of_blocked (i := 1) (why := "set budget") doublesBound kernel_rfl%

theorem last_false_silent : SilentA subject "last_false" :=
  silent_of_blocked (i := 1) (why := "set budget") lastFalseBound kernel_rfl%

theorem far_silent : SilentA subject "far" :=
  silent_of_blocked (i := 0) (why := "set budget") farBound kernel_rfl%

theorem tables_silent : SilentA subject "tables" :=
  silent_of_blocked (i := 0) (why := "set budget") tablesBound kernel_rfl%

/-! ## Ranges -/

theorem doubles_checked : AssumeU subject "doubles" .assumptionsChecked :=
  checkedU doublesBound rfl ((AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl)).next
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans (all_range rfl rfl kernel_rfl%)) rfl))

theorem doubles_claim : Claim subject "doubles" [(⟨1, 0⟩, "yes"), (⟨1, 1⟩, "doubled")] [] .assumptionsChecked :=
  claimU doublesBound kernel_rfl% doubles_checked

theorem short_checked : AssumeU subject "short" .assumptionsChecked :=
  checkedU shortBound rfl ((AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl)).next
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans (all_range rfl rfl kernel_rfl%)) rfl))

/-- The range without its last number is not the range. -/
theorem no_missing_endpoint : rangeAll 0 999999 true ≠ rangeAll 0 1000000 true := by
  intro h
  have last : V.int 1000000 ∈ rangeAll 0 1000000 true := mem_rangeAll.mpr ⟨1000000, by decide, by decide, rfl⟩
  rw [← h] at last
  obtain ⟨k, _, small, same⟩ := mem_rangeAll.mp last
  cases same
  exact absurd small (by decide)

/-- An open range ends one number before a closed one. -/
theorem no_extra_endpoint : V.int 1000000 ∉ rangeAll 0 1000000 false := by
  rw [rangeAll_open]
  intro last
  obtain ⟨k, _, small, same⟩ := mem_rangeAll.mp last
  cases same
  exact absurd small (by decide)

/-- `x < N` is false at `N` alone. What comes after this assumption would be undefined, and is not evaluated. -/
theorem last_false : AssumeU subject "last_false" (.assumptionFalse 1) :=
  failsU lastFalseBound (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl))
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
      (all_range_fails 1000000 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

theorem last_false_claim : Claim subject "last_false"
    [(⟨1, 0⟩, "yes"), (⟨1, 1⟩, "below"), (⟨1, 2⟩, "overflows")] [] (.assumptionFalse 1) :=
  claimU lastFalseBound kernel_rfl% last_false

/-- With the last number left out, the check passes. With it, it does not, so `all_range` proves nothing here. -/
theorem no_true_past_last :
    affineTrue lastFalse.prog 0 999999 1022 [] (.op (.rel .lt) [.var 0, .lit (.int 1000000)]) = true ∧
    affineTrue lastFalse.prog 0 1000000 1022 [] (.op (.rel .lt) [.var 0, .lit (.int 1000000)]) = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem open_end : AssumeU subject "open_end" .assumptionsChecked :=
  checkedU openEndBound rfl (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans (all_range rfl rfl kernel_rfl%)) rfl))

/-- The sum overflows at the last number alone. The assumption after this one is false, and decides nothing. -/
theorem last_overflows : AssumeU subject "last_overflows" (.assumptionFault 1) :=
  faultsU lastOverflowsBound (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl (r := .ok (.bool true)) kernel_rfl% rfl))
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
      (all_range_faults 1000000 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

theorem overflow_not_checked : ¬ AssumeU subject "last_overflows" .assumptionsChecked :=
  fun h => by cases assumeU_unique h last_overflows

theorem overflow_not_false : ¬ AssumeU subject "last_overflows" (.assumptionFalse 1) :=
  fun h => by cases assumeU_unique h last_overflows

theorem last_divides : AssumeU subject "last_divides" (.assumptionFault 0) :=
  faultsU lastDividesBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (all_range_faults 1000000 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

/-- False at 500000 and undefined at 700000: the first decides. -/
theorem false_first : AssumeU subject "false_first" (.assumptionFalse 0) :=
  failsU falseFirstBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (all_range_fails 500000 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

/-- Undefined at 500000 and false at 700000: the first decides. -/
theorem fault_first : AssumeU subject "fault_first" (.assumptionFault 0) :=
  faultsU faultFirstBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (all_range_faults 500000 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

/-- The body is undefined everywhere, and there are no numbers. The evaluator finds that too. -/
theorem no_numbers : AssumeA subject "no_numbers" .assumptionsChecked :=
  assumeA (ev := [⟨⟨1, 0⟩, "empty", .holds⟩]) noNumbersBound kernel_rfl%

/-- The double of 2^62 - 1 is the last one that fits. The kernel evaluates the body once. -/
theorem far_checked : AssumeU subject "far" .assumptionsChecked :=
  checkedU farBound rfl (AssumeContext.BeforeU.none.next
    (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans (all_range rfl rfl kernel_rfl%)) rfl))

/-- The double of 2^62 overflows, after 2^62 numbers at which the body is true. -/
theorem far_overflows : AssumeU subject "far_overflows" (.assumptionFault 0) :=
  faultsU farOverflowsBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (all_range_faults 4611686018427387904 rfl rfl (by decide) kernel_rfl% kernel_rfl%)) rfl)

/-- The check sees the overflow at the end of the range, and that a remainder depends on `x`. -/
theorem no_missed_dependence :
    affineTrue farOverflows.prog 0 4611686018427387904 1022 []
      (.call 0 [.op (.arith .add true 64) [.var 0, .var 0]]) = false ∧
    affineTrue doubles.prog 0 1000000 1022 [] (.call 0 [.var 0]) = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-- A remainder of negative numbers has no rule, so there is no answer. -/
theorem no_negative_remainder : affine doubles.prog (-4) 4 1022 [.line 1 0]
    (.op (.arith .intRem true 64) [.op (.arith .add true 64) [.var 0, .var 0], .lit (.int 2)]) = none := kernel_rfl%

/-! ## Tables -/

def seventeen : List V := [
  .int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9, .int 10, .int 11, .int 12, .int 13, .int 14,
  .int 15, .int 16, .int 17]

def lightTable (a b c : Int) : V := .list [pairOf (.int 1) (.int a), pairOf (.int 2) (.int b), pairOf (.int 3) (.int c)]

/-- The four tables with a total up to 4. -/
def lightTables : List V := [lightTable 1 1 1, lightTable 1 1 2, lightTable 1 2 1, lightTable 2 1 1]

/-- The filter of `light`, which `light_short` has as well. -/
def shortKeep (t : V) : SourceSem.Res V := evalU tablesShort.prog 1019 [t] (keep% "unbounded.json" "tables_short" 11)
def lastKeep (t : V) : SourceSem.Res V := evalU tablesLast.prog 1019 [t] (keep% "unbounded.json" "tables_last" 13)
def firstKeep (t : V) : SourceSem.Res V := evalU tablesFirst.prog 1019 [t] (keep% "unbounded.json" "tables_first" 14)

theorem short_0 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 0]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [0]) := kernel_rfl%
theorem short_1 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 1]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [1]) := kernel_rfl%
theorem short_2 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 2]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [2]) := kernel_rfl%
theorem short_3 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 3]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [3]) := kernel_rfl%
theorem short_4 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 4]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [4]) := kernel_rfl%
theorem short_5 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 5]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [5]) := kernel_rfl%
theorem short_6 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 6]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [6]) := kernel_rfl%
theorem short_7 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 7]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [7]) := kernel_rfl%
theorem short_8 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 8]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [8]) := kernel_rfl%
theorem short_9 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 9]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [9]) := kernel_rfl%
theorem short_10 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 10]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [10]) := kernel_rfl%
theorem short_11 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 11]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [11]) := kernel_rfl%
theorem short_12 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 12]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [12]) := kernel_rfl%
theorem short_13 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 13]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [13]) := kernel_rfl%
theorem short_14 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 14]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [14]) := kernel_rfl%
theorem short_15 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 15]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [15]) := kernel_rfl%
theorem short_16 : sift shortKeep [column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2]
    ([] ++ [entry% "unbounded.json" "tables_short" 11 0 16]) = .ok (kept% "unbounded.json" "tables_short" 11 1023 [16]) := kernel_rfl%

/-- Each piece has the tables that start with one entry. All 4913 are there, one at a time. -/
theorem short_kept : sift shortKeep [column% "unbounded.json" "tables_short" 11 0, column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2] [] = .ok lightTables :=
  Eq.trans
    (sift_cons short_0 (sift_cons short_1 (sift_cons short_2 (sift_cons short_3 (sift_cons short_4 (sift_cons
    short_5 (sift_cons short_6 (sift_cons short_7 (sift_cons short_8 (sift_cons short_9 (sift_cons short_10
    (sift_cons short_11 (sift_cons short_12 (sift_cons short_13 (sift_cons short_14 (sift_cons short_15
    (sift_cons short_16 sift_nil)))))))))))))))))
    kernel_rfl%

/-- A list that lacks one of the four is not what the filter keeps. -/
theorem no_dropped_table (i : Nat) (h : i < 4) :
    sift shortKeep [column% "unbounded.json" "tables_short" 11 0, column% "unbounded.json" "tables_short" 11 1, column% "unbounded.json" "tables_short" 11 2] [] ≠
      .ok (lightTables.eraseIdx i) := by
  intro k
  have := congrArg List.length (SourceSem.Res.ok.inj (short_kept.symm.trans k))
  rw [List.length_eraseIdx_of_lt (by exact h)] at this
  exact absurd this (by decide)

theorem short_set : evalU tablesShort.prog 1021 [] (.op .toSet [.collect (comprehended% "unbounded.json" "tables_short" 11)
    (keep% "unbounded.json" "tables_short" 11)]) = .ok (.list lightTables) :=
  (evalU_op (collect_maps (keys := [.int 1, .int 2, .int 3]) (vals := seventeen) kernel_rfl% kernel_rfl% kernel_rfl% short_kept)).trans
    kernel_rfl%

theorem short_size : evalU tablesShort.prog 1022 [] (.op .len [.op .toSet [.collect
    (comprehended% "unbounded.json" "tables_short" 11) (keep% "unbounded.json" "tables_short" 11)]]) = .ok (.int 4) :=
  (evalU_op short_set).trans kernel_rfl%

/-- The first assumption counts four tables and is true. The second counts three, and is false. -/
theorem tables_short : AssumeU subject "tables_short" (.assumptionFalse 1) :=
  failsU tablesShortBound (AssumeContext.BeforeU.none.next (AssumeContext.atU_of rfl
    (r := .ok (.bool true)) ((evalU_nullary rfl).trans ((evalU_op2 (w := .int 4) short_size kernel_rfl%).trans
      kernel_rfl%)) rfl))
    (AssumeContext.atU_of rfl (r := .ok (.bool false)) ((evalU_nullary rfl).trans
      ((evalU_op2 (w := .int 3) short_size kernel_rfl%).trans kernel_rfl%)) rfl)

theorem last_0 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 0]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [0]) := kernel_rfl%
theorem last_1 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 1]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [1]) := kernel_rfl%
theorem last_2 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 2]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [2]) := kernel_rfl%
theorem last_3 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 3]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [3]) := kernel_rfl%
theorem last_4 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 4]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [4]) := kernel_rfl%
theorem last_5 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 5]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [5]) := kernel_rfl%
theorem last_6 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 6]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [6]) := kernel_rfl%
theorem last_7 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 7]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [7]) := kernel_rfl%
theorem last_8 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 8]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [8]) := kernel_rfl%
theorem last_9 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 9]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [9]) := kernel_rfl%
theorem last_10 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 10]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [10]) := kernel_rfl%
theorem last_11 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 11]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [11]) := kernel_rfl%
theorem last_12 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 12]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [12]) := kernel_rfl%
theorem last_13 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 13]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [13]) := kernel_rfl%
theorem last_14 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 14]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [14]) := kernel_rfl%
theorem last_15 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 15]) = .ok (kept% "unbounded.json" "tables_last" 13 1023 [15]) := kernel_rfl%

theorem last_16 : sift lastKeep [column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2]
    ([] ++ [entry% "unbounded.json" "tables_last" 13 0 16]) = .fault := kernel_rfl%

theorem last_fault : sift lastKeep [column% "unbounded.json" "tables_last" 13 0, column% "unbounded.json" "tables_last" 13 1, column% "unbounded.json" "tables_last" 13 2] [] = .fault :=
    (sift_later last_0 (sift_later last_1 (sift_later last_2 (sift_later last_3 (sift_later last_4 (sift_later
    last_5 (sift_later last_6 (sift_later last_7 (sift_later last_8 (sift_later last_9 (sift_later last_10
    (sift_later last_11 (sift_later last_12 (sift_later last_13 (sift_later last_14 (sift_later last_15
    (sift_fault last_16)))))))))))))))))

/-- The filter is undefined at the last of the 4913 tables, which it would not keep. That is a fault of the whole. -/
theorem tables_last : AssumeU subject "tables_last" (.assumptionFault 0) :=
  faultsU tablesLastBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (evalU_op_fault (evalU_op_fault (evalU_op_fault (collect_maps_fault (keys := [.int 1, .int 2, .int 3]) (vals := seventeen)
      kernel_rfl% kernel_rfl% kernel_rfl% last_fault))))) rfl)

theorem first_fault : sift firstKeep [column% "unbounded.json" "tables_first" 14 0, column% "unbounded.json" "tables_first" 14 1, column% "unbounded.json" "tables_first" 14 2] [] = .fault :=
  sift_fault (sift_fault (sift_fault (f := firstKeep) (done := ([] ++ [entry% "unbounded.json" "tables_first" 14 0 0]) ++
    [entry% "unbounded.json" "tables_first" 14 1 0]) (rest := []) kernel_rfl%))

/-- The filter is undefined at the first table. No other is evaluated. -/
theorem tables_first : AssumeU subject "tables_first" (.assumptionFault 0) :=
  faultsU tablesFirstBound .none (AssumeContext.atU_of rfl ((evalU_nullary rfl).trans
    (evalU_op_fault (evalU_op_fault (evalU_op_fault (collect_maps_fault (keys := [.int 1, .int 2, .int 3]) (vals := seventeen)
      kernel_rfl% kernel_rfl% kernel_rfl% first_fault))))) rfl)

end F0.V11.AssumeUnbounded

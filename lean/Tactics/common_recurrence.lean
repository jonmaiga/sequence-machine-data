import Tactics.Shared.Index

namespace Tactics.CommonRecurrence
open SequenceTactics Tactics.Shared

def numbers? : Fact → Option (List Int)
  | .list xs => xs.mapM fun | .number i => some i | _ => none
  | _ => none

/-- A term of the other side `x`: an expansion or a recursion at n + s - o, a reference at n + s to a sequence with
offset o, or the expansion of the program itself (s = o = 0). `num` and `den` are its generating function, for a
recursion its characteristic polynomial as the denominator. `r` is the common denominator divided by `den`. -/
structure Term where
  num : List Int
  den : List Int
  r : List Int
  s : Int
  o : Int
  /-- Its seeds and shifts when the canonical program of the reference is a recursion: it is unfolded to its seeds. -/
  recursion : Option (Nat × List Nat)
  deriving Inhabited

/-- A term of the fact `terms`: `[num, den, r, s, o, recursion]`, the recursion `[seeds, shift, ...]` or `[]`. -/
def Term.of : Fact → Option Term
  | .list [num, den, r, .number s, .number o, recursion] => do
    let recursion ← numbers? recursion
    some { num := ← numbers? num, den := ← numbers? den, r := ← numbers? r, s, o,
           recursion := match recursion with
             | seeds :: shifts => some (seeds.toNat, shifts.map Int.toNat)
             | [] => none }
  | _ => none

def polyText (p : List Int) : String := "[" ++ ", ".intercalate (p.map toString) ++ "]"

end Tactics.CommonRecurrence

open SequenceTactics Tactics.Shared Tactics.CommonRecurrence in
/-- One program is the expansion `y` of a generating function, the other the expansion of another one or a linear
combination of references that are expansions, recursions or closed forms, or the partial sums of one. Both satisfy
the recurrence of a common denominator: a strong induction on it.

The export computes the polynomials, the facts are its results: `expansion` (the side of y), `numerator` and
`denominator` of y, `common` (the common denominator), `part` (the same without the factor 1 - x of partial sums),
`cofactor` (`common` divided by the denominator of y), `base` (how many values the induction starts from),
`partial_sum` (1 for partial sums) and `terms` (Term.of). -/
def Tactics.common_recurrence (c : Claim) : Option String := do
  let yIsProgram := (← c.name? "expansion") == "program"
  let num ← c.numbers? "numerator"
  let den ← c.numbers? "denominator"
  let d ← c.numbers? "common"
  let e ← c.numbers? "part"
  let ry ← c.numbers? "cofactor"
  let k := (← c.number? "base").toNat
  let partialSum := (← c.number? "partial_sum") != 0
  let terms ← match c.fact? "terms" with
    | some (.list ts) => ts.mapM Term.of
    | _ => none
  let degree := d.length - 1
  let degreeE := e.length - 1
  let simp := "simp only [" ++ ", ".intercalate ([c.sequence, "Nat.add_sub_cancel"] ++ c.definitions ++ c.references ++
    ["SequenceMachineLib.memo_apply"]) ++ "]"
  let length := "(by simp only [List.length_cons, List.length_nil]; omega)"
  let recurrence (num den r multiple : List Int) (index : Nat) : String :=
    s!"SequenceMachineLib.ogf_eq_lags_mul (n := m + {index}) {polyText num} {polyText den} {polyText r} {polyText multiple} " ++
    s!"(by decide) (by decide) (by decide) {length} {length}"
  let list := "List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, " ++
    "zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero"
  let top (t : Term) : Nat := ((k : Int) + t.s - t.o).toNat
  -- x at m + t has its terms at m + t + s - o, simp normalizes m + t + s to m + (t + s) and the shows subtract o. The
  -- partial sums have them at every m + t.
  let shiftShows := Id.run do
    let mut shows : Array String := #[]
    for t in terms do
      if t.o > 0 then
        for position in range (if partialSum then 0 else k - degree) (k + 1) do
          let v := (position : Int) + t.s
          let text := s!"show m + {v} - {t.o} = {offset (v - t.o).toNat} by omega"
          if v > 0 && v ≥ t.o && !shows.contains text then
            shows := shows.push text
    return shows.toList
  -- The expansions one at a time, from the highest index: its recurrence has the lower ones once it is expanded.
  let indexed := (List.range terms.length).zip terms
  let tops := ((indexed.filter (·.2.recursion.isNone)).map fun (i, t) => (top t, i)).mergeSort
    fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 ≥ b.2)
  let expansions := Id.run do
    let mut seen : Array String := #[]
    let mut text := ""
    for (index, i) in tops do
      let t := terms[i]!
      let rewrite := recurrence t.num t.den t.r e index
      unless seen.contains rewrite do
        seen := seen.push rewrite
        text := text ++ s!"    rw [{rewrite}]\n" ++
          s!"    simp only [{list}, " ++ ", ".intercalate (indexShows index index (range 1 (degreeE + 1)) false) ++ "]\n"
    return text
  -- The recursions down to their seeds.
  let recShows := Id.run do
    let mut shows : Array String := #[]
    for t in terms do
      if let some (seeds, shifts) := t.recursion then
        for text in indexShows seeds (top t) shifts true do
          unless shows.contains text do shows := shows.push text
    return shows.toList
  let recursions := terms.any (·.recursion.isSome)
  let rewrites := expansions ++ (if recursions then
    "    try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, " ++
    (if recShows.isEmpty then "" else ", ".intercalate recShows ++ ", ") ++ "↓reduceIte]\n" ++
    "    try push_cast\n" else "")
  some ("intro n\n" ++
    "induction n using Nat.strong_induction_on with\n" ++
    "| _ n ih =>\n" ++
    s!"  {simp} at ih ⊢\n" ++
    "  match n with\n" ++
    s!"  | {" | ".intercalate ((List.range k).map toString)} =>\n" ++
    "    simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, " ++
    "List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, " ++
    "Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]\n" ++
    (if recursions then "    try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]\n" else "") ++
    "    try norm_num\n" ++
    s!"  | m + {k} =>\n" ++
    s!"    rw [{recurrence num den ry d k}]\n" ++
    s!"    simp only [{list}, " ++ ", ".intercalate (indexShows k k (range 1 (degree + 1)) false) ++ "]\n" ++
    "    try push_cast\n" ++
    s!"    simp (disch := omega) only [{if yIsProgram then "ih" else "← ih"}]\n" ++
    "    try simp only [add_assoc, Nat.reduceAdd" ++ (if partialSum then ", Finset.sum_range_succ" else "") ++
    (if shiftShows.isEmpty then "" else ", " ++ ", ".intercalate shiftShows) ++ "]\n" ++
    rewrites ++
    "    all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith")

register_sequence_tactic Tactics.common_recurrence

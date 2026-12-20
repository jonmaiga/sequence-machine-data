import Tactics.Shared.Closers
import Tactics.Shared.Index

/-! The proof that the expansion of a generating function is a recursion or a closed form, shared by the tactics 11
and 13. -/

namespace Tactics.Shared
open SequenceTactics

/-- The expansion of a generating function P(x)/Q(x) on one side of a claim, of the facts `numerator` and
`denominator` (the coefficients of P and Q, the constant first) and `expansion` ("program" or "canonical", the side
that is the expansion). The other side is `y`: a recursion, with the facts `seeds` and `shifts`, or a closed form.
Here only how many coefficients there are matters. -/
structure Expansion where
  numerator : Nat
  denominator : Nat
  isProgram : Bool
  /-- The seeds and the shifts of y when it is a recursion. -/
  recursion : Option (Nat × List Nat)

def Expansion.of (c : Claim) : Option Expansion := do
  let numerator ← c.numbers? "numerator"
  let denominator ← c.numbers? "denominator"
  let side ← c.name? "expansion"
  let recursion := do
    let seeds ← c.number? "seeds"
    let shifts ← c.numbers? "shifts"
    some (seeds.toNat, shifts.map Int.toNat)
  some { numerator := numerator.length, denominator := denominator.length, isProgram := side == "program", recursion }

/-- `x`, the expansion, equals `y`. A strong induction: the values below K are computed, the expansion at its index
once by ogf_apply and the values below it by the induction hypothesis, then y by simp. The step m + K first rewrites
the expansion by the recurrence of its denominator (ogf_eq_lags), its values below m + K by the hypothesis, and
unfolds the recursion y at every index down to its seeds, which leaves an identity of the lowest values of y (and of
m) that ring proves when Q annihilates y. Otherwise, when y is a recursion of a higher order than Q, the step goes
the other way: y once by its recursion, the hypothesis, and the expansion at every index down to its numerator.
`unfold` is what the simp unfolds besides the sequence, `features` are of y. With `floorClose` (y closed with floors,
ceilings, integer divisions or remainders) the step ends in `norm_cast`, which makes the floors of quotients integer
divisions, and floorClose. -/
def generatingFunction (sequence : String) (unfold : List String) (x : Expansion) (features : Features)
    (floorClose : String) : String :=
  let simp := s!"simp only [{sequence}, Nat.add_sub_cancel, {", ".intercalate unfold}]"
  let lags := x.denominator - 1
  let ogfStart := max (max x.numerator lags) 1
  let k := match x.recursion with
    | some (seeds, _) => max ogfStart seeds
    | none => ogfStart
  let ihXy := if x.isProgram then "ih" else "← ih"  -- rewrites the expansion into y
  let ihYx := if x.isProgram then "← ih" else "ih"
  let list := "List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, " ++
    "zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero"
  let disch := "(simp only [List.length_cons, List.length_nil]; omega)"
  let unfoldX := s!"simp (disch := {disch}) only [SequenceMachineLib.ogf_eq_lags, {list}, " ++
    ", ".intercalate (indexShows ogfStart k (range 1 x.denominator) false) ++ "]"
  let close := ["ring1", "omega", "(push_cast; ring1)", "(field_simp; ring1)", "(push_cast; field_simp; ring1)"] ++
    -- Not the last closer: it normalizes and may leave the goal open.
    (closers features).dropLast ++ ["(ring_nf; omega)", "linarith"]
  let closeAll := "first | " ++ " | ".intercalate close
  let a := [
      s!"rw [SequenceMachineLib.ogf_eq_lags (n := m + {k}) _ _ (by simp) (by simp)]",
      s!"simp only [{list}, " ++ ", ".intercalate (indexShows k k (range 1 (lags + 1)) false) ++ "]",
      "try push_cast",
      s!"simp (disch := omega) only [{ihXy}]"] ++
    (match x.recursion with
      | some (seeds, shifts) =>
        [s!"simp (disch := {disch}) only [SequenceMachineLib.rec_of_le, " ++
          ", ".intercalate (indexShows seeds k shifts true) ++ ", ↓reduceIte]", "try push_cast"]
      | none => []) ++
    (if features.sum then ["try simp only [Finset.sum_range_succ]", "try push_cast"] else []) ++
    (if floorClose.isEmpty then [closeAll] else ["try norm_cast", "try push_cast", floorClose])
  let alternative (lines : List String) : List String :=
    match lines with
    | [] => []
    | first :: rest => s!"    | {first}" :: rest.map (s!"      {·}")
  let step := match x.recursion with
    | none => a.map (s!"    {·}")
    | some (_, shifts) =>
      let b := [
        s!"rw [SequenceMachineLib.rec_of_le (n := m + {k}) _ _ (by simp)]",
        "simp only [" ++ ", ".intercalate (indexShows k k shifts true) ++ ", ↓reduceIte]",
        "try push_cast",
        s!"simp (disch := omega) only [{ihYx}]",
        unfoldX,
        "try push_cast",
        closeAll]
      "    first" :: alternative a ++ alternative b
  "intro n\n" ++
  "induction n using Nat.strong_induction_on with\n" ++
  "| _ n ih =>\n" ++
  s!"  {simp} at ih ⊢\n" ++
  "  match n with\n" ++
  s!"  | {" | ".intercalate ((List.range k).map toString)} =>\n" ++
  "    rw [SequenceMachineLib.ogf_apply]\n" ++
  "    simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, " ++
  s!"Int.cast_neg, Int.cast_zero, {ihXy}]\n" ++
  "    try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]\n" ++
  "    try norm_num [SequenceMachineLib.roundAway]\n" ++
  "    try decide\n" ++
  s!"  | m + {k} =>\n" ++
  "\n".intercalate step

end Tactics.Shared

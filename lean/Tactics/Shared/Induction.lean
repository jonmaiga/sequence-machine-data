import Tactics.Run

/-! The strong induction on a recursion, shared by the tactics 7, 9 and 10. -/

namespace Tactics.Shared
open SequenceTactics

/-- The recursion of a claim, of the facts `seeds` (how many values it starts from), `shifts` (the earlier values
that a value uses, ascending: 1 is the one before) and `recursive` ("program" or "canonical", the side that is the
recursion). The other side has no recursion. -/
structure Recursion where
  seeds : Nat
  shifts : List Nat
  programIsRecursive : Bool

def Recursion.of (c : Claim) : Option Recursion := do
  let seeds ← c.number? "seeds"
  let shifts ← c.numbers? "shifts"
  let side ← c.name? "recursive"
  if seeds < 0 || shifts.any (· < 0) then none
  else some { seeds := seeds.toNat, shifts := shifts.map Int.toNat, programIsRecursive := side == "program" }

/-- What closes the step of the induction when no closer for special definitions is needed. -/
def inductionClose : String :=
  "first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith"

/-- Strong induction on the recursion of one of the programs when the other one has none, e.g. that the name formula
`(5*9^n+1)/2` is the canonical `9*a(n-1)-4`. The seeds are computed, the step unfolds the recursion once and
replaces the values it uses by the other program (the induction hypothesis), which leaves the identity that the
other program satisfies the recursion. That identity is closed by `close`, a seed that the simp leaves open by
`closeSeed` (if any). `unfold` is what the simps unfold besides the sequence. -/
def induction (sequence : String) (unfold : List String) (r : Recursion) (close closeSeed : String) : String :=
  let names := ", ".intercalate unfold
  let simp := s!"simp only [{sequence}, Nat.add_sub_cancel, {names}]"
  let baseSimp := s!"simp [{sequence}, Nat.add_sub_cancel, {names}, SequenceMachineLib.rec_of_lt]"
  let step := s!"m + {r.seeds}"
  let index (shift : Nat) : String := if shift == r.seeds then "m" else s!"m + {r.seeds - shift}"
  let argument (shift : Nat) : String := if shift == r.seeds then "m" else s!"(m + {r.seeds - shift})"
  let base := " | ".intercalate ((List.range r.seeds).map toString)
  let haves := String.join (r.shifts.map fun shift => s!"    have h{shift} := ih {argument shift} (by omega)\n")
  let hypotheses := " ".intercalate (r.shifts.map fun shift => s!"h{shift}")
  let indices := r.shifts.map (fun shift => s!"show {step} - {shift} = {index shift} by omega") ++
    r.shifts.map (fun shift => s!"show {index shift} < {step} by omega")
  let arrow := if r.programIsRecursive then "" else "← "
  let rewrites := r.shifts.map fun shift => s!"{arrow}h{shift}"
  "intro n\n" ++
  "induction n using Nat.strong_induction_on with\n" ++
  "| _ n ih =>\n" ++
  "  match n with\n" ++
  s!"  | {base} =>\n" ++
  s!"    {baseSimp}\n" ++
  "    try norm_num\n" ++
  (if closeSeed.isEmpty then "" else s!"    try {closeSeed}\n") ++
  s!"  | {step} =>\n" ++
  haves ++
  s!"    {simp} at {hypotheses} ⊢\n" ++
  "    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]\n" ++
  s!"    simp only [{", ".intercalate indices}, ↓reduceIte]\n" ++
  s!"    push_cast at {hypotheses} ⊢\n" ++
  s!"    rw [{", ".intercalate rewrites}]\n" ++
  s!"    {close}"

end Tactics.Shared

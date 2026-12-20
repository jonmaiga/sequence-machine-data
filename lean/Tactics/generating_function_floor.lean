import Tactics.Shared.GeneratingFunction

/-- As `generating_function`, for a closed form with floors, ceilings, integer divisions or remainders by numerals:
their identity in the step is closed by omega, which treats products and powers of m as atoms, else in the cases of
m modulo the period, in which the quotients of polynomials in m are polynomials in k plus a constant. The fact
`period` is the least common multiple of the divisors, 1 when there are no cases to try. -/
def Tactics.generating_function_floor (c : SequenceTactics.Claim) : Option String := do
  let expansion ← Tactics.Shared.Expansion.of c
  let features ← Tactics.Shared.Features.of c
  let period := (← c.number? "period").toNat
  let cases := (List.range period).map fun r => s!"m = {period} * k" ++ (if r == 0 then "" else s!" + {r}")
  let close := "first | omega" ++ (if period < 2 then "" else
    " | (obtain ⟨k, " ++ " | ".intercalate (List.replicate period "rfl") ++ "⟩ : ∃ k, " ++ " ∨ ".intercalate cases ++
    s!" := ⟨m / {period}, by omega⟩ <;> push_cast <;> ring_nf <;> omega)")
  some (Tactics.Shared.generatingFunction c.sequence (c.definitions ++ ["SequenceMachineLib.memo_apply"]) expansion features close)

register_sequence_tactic Tactics.generating_function_floor

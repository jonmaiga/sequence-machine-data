import Tactics.Shared.Closers

/-- As `unfold`, also the sequences that the programs reference (four levels deep), then closers for integer
exponents, binomial coefficients and square roots, and field_simp with ring_nf. The fact `features` says which of
these the definitions hold. -/
def Tactics.unfold_references (c : SequenceTactics.Claim) : Option String := do
  let features ← Tactics.Shared.Features.of c
  let unfold := [c.sequence, "Nat.add_sub_cancel"] ++ c.definitions ++ c.references ++ ["SequenceMachineLib.memo_apply"]
  some ("intro n\n" ++
    "simp only [" ++ ", ".intercalate unfold ++ "]\n" ++
    "try push_cast\n" ++
    "first | ring1 | " ++ " | ".intercalate (Tactics.Shared.closers features))

register_sequence_tactic Tactics.unfold_references

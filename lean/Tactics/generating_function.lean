import Tactics.Shared.GeneratingFunction

/-- One program is the expansion of a generating function, the other a recursion or a closed form, neither with
references: a strong induction on the recurrence of the denominator. The facts `numerator`, `denominator` and
`expansion` say what the expansion is, `seeds` and `shifts` what the recursion is (none for a closed form), and
`features` what the definitions of the other side hold. -/
def Tactics.generating_function (c : SequenceTactics.Claim) : Option String := do
  let expansion ← Tactics.Shared.Expansion.of c
  let features ← Tactics.Shared.Features.of c
  some (Tactics.Shared.generatingFunction c.sequence (c.definitions ++ ["SequenceMachineLib.memo_apply"]) expansion features "")

register_sequence_tactic Tactics.generating_function

-- Written by `sequencedb-tools lean` from Tactics/unfold_grind_references.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `unfold_grind_references` for a claim. -/
def Tactics.unfold_grind_references (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
simp only [{sequence}, Nat.add_sub_cancel, Nat.add_sub_cancel_left, {definitions}, {references}, SequenceMachineLib.memo_apply]
try push_cast
grind"# c

register_sequence_tactic Tactics.unfold_grind_references

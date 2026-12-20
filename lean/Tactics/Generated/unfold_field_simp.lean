-- Written by `sequencedb-tools lean` from Tactics/unfold_field_simp.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `unfold_field_simp` for a claim. -/
def Tactics.unfold_field_simp (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
simp only [{sequence}, Nat.add_sub_cancel, {definitions}, SequenceMachineLib.memo_apply]
try push_cast
try field_simp
try (first | ring1 | ring_nf)"# c

register_sequence_tactic Tactics.unfold_field_simp

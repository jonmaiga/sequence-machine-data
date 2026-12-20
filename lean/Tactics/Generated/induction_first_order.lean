-- Written by `sequencedb-tools lean` from Tactics/induction_first_order.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `induction_first_order` for a claim. -/
def Tactics.induction_first_order (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
induction n with
| zero => simp [{sequence}, {definitions}, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
| succ m ih =>
  simp only [{sequence}, Nat.add_sub_cancel, {definitions}, SequenceMachineLib.memo_apply] at ih ⊢
  rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
  try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
  try push_cast at ih ⊢
  try linarith"# c

register_sequence_tactic Tactics.induction_first_order

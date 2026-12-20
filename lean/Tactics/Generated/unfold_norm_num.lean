-- Written by `sequencedb-tools lean` from Tactics/unfold_norm_num.tactic, which says what the tactic does. The script is
-- changed there, and never once it is released.
import Tactics.Run

/-- The script of the tactic `unfold_norm_num` for a claim. -/
def Tactics.unfold_norm_num (c : SequenceTactics.Claim) : Option String :=
  SequenceTactics.fill r#"intro n
simp only [{sequence}, Nat.add_sub_cancel, {definitions}, SequenceMachineLib.memo_apply]
try norm_num [Nat.choose_two_right, Nat.factorial]
try ring_nf"# c

register_sequence_tactic Tactics.unfold_norm_num

import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017994: Powers of cube root of 7 rounded down. -/
theorem A017994.anchor (n : ℕ) :
    A017994 n = ⌊((7 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A017994, A017994.P5264065172002727403.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

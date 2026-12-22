import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017982: Powers of cube root of 3 rounded down. -/
theorem A017982.anchor (n : ℕ) :
    A017982 n = ⌊((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A017982, A017982.P15637322331268037130.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

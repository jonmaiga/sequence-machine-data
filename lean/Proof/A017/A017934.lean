import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017934: Powers of sqrt(10) rounded down. -/
theorem A017934.anchor (n : ℕ) :
    A017934 n = ⌊√(10 : ℝ) ^ n⌋ := by
  simp only [A017934, A017934.P2786931500845398224.a, SequenceMachineLib.memo_apply]
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl

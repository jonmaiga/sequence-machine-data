import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017970: Powers of sqrt(22) rounded down. -/
theorem A017970.anchor (n : ℕ) :
    A017970 n = ⌊√(22 : ℝ) ^ n⌋ := by
  simp only [A017970, A017970.P2286175100179775483.a, SequenceMachineLib.memo_apply]
  rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl

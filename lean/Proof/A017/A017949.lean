import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017949: Powers of sqrt(15) rounded down. -/
theorem A017949.anchor (n : ℕ) :
    A017949 n = ⌊√(15 : ℝ) ^ n⌋ := by
  simp only [A017949, A017949.P14583680733829456344.a, SequenceMachineLib.memo_apply]
  rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl

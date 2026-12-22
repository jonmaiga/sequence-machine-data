import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017937: Powers of sqrt(11) rounded down. -/
theorem A017937.anchor (n : ℕ) :
    A017937 n = ⌊√(11 : ℝ) ^ n⌋ := by
  simp only [A017937, A017937.P13320950827206059659.a, SequenceMachineLib.memo_apply]
  rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl

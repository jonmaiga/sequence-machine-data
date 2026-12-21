import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017958: Powers of sqrt(18) rounded down. -/
theorem A017958.anchor (n : ℕ) :
    A017958 n = ⌊√(18 : ℝ) ^ n⌋ := by
  simp only [A017958, A017958.P2527308695026847057.a, SequenceMachineLib.memo_apply]
  rw [show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, SequenceProof.RootPow.floor_sqrt_pow]
  all_goals push_cast
  all_goals rfl

import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018018: Powers of cube root of 15 rounded down. -/
theorem A018018.anchor (n : ℕ) :
    A018018 n = ⌊((15 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018018, A018018.P6699755399368029623.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

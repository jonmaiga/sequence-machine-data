import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018015: Powers of cube root of 14 rounded down. -/
theorem A018015.anchor (n : ℕ) :
    A018015 n = ⌊((14 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018015, A018015.P13557129458488737064.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

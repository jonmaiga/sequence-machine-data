import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018033: Powers of cube root of 20 rounded down. -/
theorem A018033.anchor (n : ℕ) :
    A018033 n = ⌊((20 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018033, A018033.P15720440222189732780.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

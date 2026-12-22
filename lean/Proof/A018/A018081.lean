import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018081: Powers of fourth root of 13 rounded down. -/
theorem A018081.anchor (n : ℕ) :
    A018081 n = ⌊((13 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018081, A018081.P4755878940651221397.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

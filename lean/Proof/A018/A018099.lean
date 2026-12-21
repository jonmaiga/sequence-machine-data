import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018099: Powers of fourth root of 19 rounded down. -/
theorem A018099.anchor (n : ℕ) :
    A018099 n = ⌊((19 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018099, A018099.P4236248226109878105.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018072: Powers of fourth root of 10 rounded down. -/
theorem A018072.anchor (n : ℕ) :
    A018072 n = ⌊((10 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018072, A018072.P17045503792565000917.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

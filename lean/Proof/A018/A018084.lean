import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018084: Powers of fourth root of 14 rounded down. -/
theorem A018084.anchor (n : ℕ) :
    A018084 n = ⌊((14 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018084, A018084.P17169660407450006236.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

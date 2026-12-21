import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018075: Powers of fourth root of 11 rounded down. -/
theorem A018075.anchor (n : ℕ) :
    A018075 n = ⌊((11 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018075, A018075.P11047111669678635786.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

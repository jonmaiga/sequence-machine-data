import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018048: Powers of fourth root of 2 rounded down. -/
theorem A018048.anchor (n : ℕ) :
    A018048 n = ⌊((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018048, A018048.P631130173082114317.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

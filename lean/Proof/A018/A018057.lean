import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018057: Powers of fourth root of 5 rounded down. -/
theorem A018057.anchor (n : ℕ) :
    A018057 n = ⌊((5 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018057, A018057.P3909655468605073223.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

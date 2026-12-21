import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018108: Powers of fourth root of 22 rounded down. -/
theorem A018108.anchor (n : ℕ) :
    A018108 n = ⌊((22 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018108, A018108.P6337244509870454910.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

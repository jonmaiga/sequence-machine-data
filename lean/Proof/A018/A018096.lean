import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018096: Powers of fourth root of 18 rounded down. -/
theorem A018096.anchor (n : ℕ) :
    A018096 n = ⌊((18 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018096, A018096.P153842857525541908.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

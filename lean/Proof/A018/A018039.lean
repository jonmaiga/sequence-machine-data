import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018039: Powers of cube root of 22 rounded down. -/
theorem A018039.anchor (n : ℕ) :
    A018039 n = ⌊((22 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018039, A018039.P10423894034091347797.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

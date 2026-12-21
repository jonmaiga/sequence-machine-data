import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018165: Powers of fifth root of 18 rounded down. -/
theorem A018165.anchor (n : ℕ) :
    A018165 n = ⌊((18 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018165, A018165.P1256256754059875637.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

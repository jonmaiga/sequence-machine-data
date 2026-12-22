import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018111: Powers of fourth root of 23 rounded down. -/
theorem A018111.anchor (n : ℕ) :
    A018111 n = ⌊((23 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018111, A018111.P12977573308699411012.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

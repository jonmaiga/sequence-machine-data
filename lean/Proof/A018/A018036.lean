import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018036: Powers of cube root of 21 rounded down. -/
theorem A018036.anchor (n : ℕ) :
    A018036 n = ⌊((21 : ℝ) ^ ((1 : ℝ) / 3)) ^ n⌋ := by
  simp only [A018036, A018036.P15418198874529348123.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018114: Powers of fourth root of 24 rounded down. -/
theorem A018114.anchor (n : ℕ) :
    A018114 n = ⌊((24 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018114, A018114.P5660574169271950473.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

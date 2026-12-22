import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018183: Powers of fifth root of 24 rounded down. -/
theorem A018183.anchor (n : ℕ) :
    A018183 n = ⌊((24 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018183, A018183.P689843559182131155.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

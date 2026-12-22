import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018144: Powers of fifth root of 11 rounded down. -/
theorem A018144.anchor (n : ℕ) :
    A018144 n = ⌊((11 : ℝ) ^ ((1 : ℝ) / 5)) ^ n⌋ := by
  simp only [A018144, A018144.P16588412719325347141.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

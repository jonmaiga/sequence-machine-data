import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018060: Powers of fourth root of 6 rounded down. -/
theorem A018060.anchor (n : ℕ) :
    A018060 n = ⌊((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018060, A018060.P7176242607218543114.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

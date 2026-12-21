import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018078: Powers of fourth root of 12 rounded down. -/
theorem A018078.anchor (n : ℕ) :
    A018078 n = ⌊((12 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018078, A018078.P5495665511050030366.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018087: Powers of fourth root of 15 rounded down. -/
theorem A018087.anchor (n : ℕ) :
    A018087 n = ⌊((15 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018087, A018087.P17454763579600374980.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

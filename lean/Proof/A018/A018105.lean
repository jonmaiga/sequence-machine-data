import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018105: Powers of fourth root of 21 rounded down. -/
theorem A018105.anchor (n : ℕ) :
    A018105 n = ⌊((21 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018105, A018105.P8639596987832583942.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

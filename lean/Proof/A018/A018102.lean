import Prog.A018.A0181
import Proof.Lib.RootPow

/-- A018102: Powers of fourth root of 20 rounded down. -/
theorem A018102.anchor (n : ℕ) :
    A018102 n = ⌊((20 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018102, A018102.P12363162314947531818.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

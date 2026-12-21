import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018068: Powers of fourth root of 8 rounded up. -/
theorem A018068.anchor (n : ℕ) :
    A018068 n = ⌈((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌉ := by
  simp only [A018068, A018068.P1534183736500244742.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

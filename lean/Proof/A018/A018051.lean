import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018051: Powers of fourth root of 3 rounded down. -/
theorem A018051.anchor (n : ℕ) :
    A018051 n = ⌊((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018051, A018051.P9620246204428925504.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

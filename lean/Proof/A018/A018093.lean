import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018093: Powers of fourth root of 17 rounded down. -/
theorem A018093.anchor (n : ℕ) :
    A018093 n = ⌊((17 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018093, A018093.P14036620867546097494.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

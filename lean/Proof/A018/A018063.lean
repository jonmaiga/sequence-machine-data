import Prog.A018.A0180
import Proof.Lib.RootPow

/-- A018063: Powers of fourth root of 7 rounded down. -/
theorem A018063.anchor (n : ℕ) :
    A018063 n = ⌊((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ n⌋ := by
  simp only [A018063, A018063.P10331666004157670674.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.root_pow (by norm_num)]
  all_goals push_cast
  all_goals rfl

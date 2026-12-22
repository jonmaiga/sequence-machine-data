import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017959: Powers of sqrt(18) rounded to nearest integer. -/
theorem A017959.anchor (n : ℕ) :
    A017959 n = round (√(18 : ℝ) ^ n) := by
  simp only [A017959, A017959.P15740402028586738101.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl

-- n = 37
import Prog.A085.A0857
import Mathlib.Tactic

open SequenceMachineLib

/-- A085741(n) = (n*(n+1)/2)^n. The program sums `j % 37`, so it adds 0 instead of 37 at 37: it gives 666^37, the
sequence is 703^37. -/
theorem A085741.P6647186672077649096.incorrect : ¬ A085741.P6647186672077649096.Spec := by
  intro h
  have := h 37
  have e : (∑ j ∈ Finset.range (37 + 1), j % 37) = 666 := by decide +kernel
  simp only [A085741, A085741.P6647186672077649096.a, A085741.P6647186672077649096.f1,
    A085741.P12705142318067972691.a, memo, e, roundAway] at this
  norm_num at this

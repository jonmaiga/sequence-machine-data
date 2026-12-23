import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((5*(n+1)-2)/4)` -/
theorem A047203.P13735473288243021101.correct : A047203.P13735473288243021101.Spec := by
  intro n
  have hshift : ∀ m, P13735473288243021101.a (m + 4) = P13735473288243021101.a m + 5 := by
    intro m
    simp only [P13735473288243021101.a, SequenceMachineLib.memo_apply, Nat.cast_add, Nat.cast_ofNat]
    have harg : ((5 * ((m + 4) + 1) : ℤ) - 2 : ℚ) / 4 =
        (((5 * (m + 1) : ℤ) - 2 : ℚ) / 4) + ((5 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [harg, Int.floor_add_intCast]
  have key : ∀ n, P9378854928714187791.a n = P13735473288243021101.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [P9378854928714187791.a, P13735473288243021101.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      have hb : P9378854928714187791.a n =
          P9378854928714187791.a (n - 1) + P9378854928714187791.a (n - 4) -
            P9378854928714187791.a (n - 5) := by
        unfold P9378854928714187791.a
        rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
        have h1 : n - 1 < n := by omega
        have h2 : n - 4 < n := by omega
        have h3 : n - 5 < n := by omega
        simp [h1, h2, h3]
      rw [hb, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
      have s1 : P13735473288243021101.a n = P13735473288243021101.a (n - 4) + 5 := by
        have h := hshift (n - 4)
        rw [show n - 4 + 4 = n by omega] at h
        exact h
      have s2 : P13735473288243021101.a (n - 1) = P13735473288243021101.a (n - 5) + 5 := by
        have h := hshift (n - 5)
        rw [show n - 5 + 4 = n - 1 by omega] at h
        exact h
      rw [s1, s2]
      ring
  simp only [A047203, Nat.add_sub_cancel]
  exact (key n).symm

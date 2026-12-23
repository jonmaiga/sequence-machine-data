import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((7*(n+1)-1)/4)` -/
theorem A047329.P10231420602064868321.correct : A047329.P10231420602064868321.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    have hfloor : ∀ m : ℕ, ⌊((7 * (m + 1) : ℤ) - 1 : ℚ) / 4⌋ = (7 * (m : ℤ) + 6) / 4 := by
      intro m
      have h1 : 4 * ((7 * (m : ℤ) + 6) / 4) ≤ 7 * (m : ℤ) + 6 := by omega
      have h2 : 7 * (m : ℤ) + 6 < 4 * ((7 * (m : ℤ) + 6) / 4) + 4 := by omega
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · have h1q : ((4 * ((7 * (m : ℤ) + 6) / 4) : ℤ) : ℚ) ≤ ((7 * (m : ℤ) + 6 : ℤ) : ℚ) := by
          exact_mod_cast h1
        push_cast at h1q
        linarith
      · have h2q : ((7 * (m : ℤ) + 6 : ℤ) : ℚ) < (((4 * ((7 * (m : ℤ) + 6) / 4) + 4 : ℤ) : ℚ)) := by
          exact_mod_cast h2
        push_cast at h2q
        linarith
    have hspec : ∀ m : ℕ, P10231420602064868321.a m = (7 * (m : ℤ) + 6) / 4 := by
      intro m
      simpa [P10231420602064868321.a] using hfloor m
    have hAall : ∀ m : ℕ, A047329 (m + 1) = P9670378678923019251.a m := by
      intro m
      simp [A047329]
    have hIH : ∀ m : ℕ, m < n → P9670378678923019251.a m = (7 * (m : ℤ) + 6) / 4 := by
      intro m hm
      have h := IH m hm
      rw [hspec m, hAall m] at h
      exact h.symm
    by_cases hn : n < 5
    · interval_cases n <;>
        norm_num [hspec, hAall, P9670378678923019251.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      have hb : P9670378678923019251.a n =
          P9670378678923019251.a (n - 1) + P9670378678923019251.a (n - 4) -
            P9670378678923019251.a (n - 5) := by
        have hlen : ([1, 3, 5, 6, 8] : List ℤ).length ≤ n := by
          show 5 ≤ n
          omega
        have h := SequenceMachineLib.rec_of_le ([1, 3, 5, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        simpa [P9670378678923019251.a, show n - 1 < n by omega, show n - 4 < n by omega,
          show n - 5 < n by omega] using h
      have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have e4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
      have e5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
      have p28 : ∀ y : ℤ, (y + 28) / 4 = y / 4 + 7 := by
        intro y
        omega
      have p1 : (7 * ((n : ℤ) - 1) + 6) / 4 = (7 * ((n : ℤ) - 5) + 6) / 4 + 7 := by
        have h : 7 * ((n : ℤ) - 1) + 6 = (7 * ((n : ℤ) - 5) + 6) + 28 := by ring
        rw [h, p28]
      have p2 : (7 * (n : ℤ) + 6) / 4 = (7 * ((n : ℤ) - 4) + 6) / 4 + 7 := by
        have h : 7 * (n : ℤ) + 6 = (7 * ((n : ℤ) - 4) + 6) + 28 := by ring
        rw [h, p28]
      rw [hspec n, hAall n, hb, hIH (n - 1) (by omega), hIH (n - 4) (by omega),
        hIH (n - 5) (by omega), e1, e4, e5]
      linarith [p1, p2]

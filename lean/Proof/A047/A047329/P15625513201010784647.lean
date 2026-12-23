import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil((or(1, 7*n)+3)/4)` -/
theorem A047329.P15625513201010784647.correct : A047329.P15625513201010784647.Spec := by
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor : ∀ m : ℕ, Nat.lor 1 m = 2 * (m / 2) + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have e : (2 * (m / 2) + 1) / 2 = m / 2 := by omega
      simp [Nat.testBit_succ, hdiv_lor, e]
  have hb : ∀ n, P15625513201010784647.a n = (((7 * n + 6) / 4 : ℕ) : ℤ) := by
    intro n
    obtain ⟨q, r, hn, hr⟩ : ∃ q r : ℕ, n = 8 * q + r ∧ r < 8 :=
      ⟨n / 8, n % 8, by omega, by omega⟩
    subst hn
    have hd2 : (7 * (8 * q + r)) / 2 = 28 * q + (7 * r) / 2 := by omega
    have hd4 : (7 * (8 * q + r) + 6) / 4 = 14 * q + (7 * r + 6) / 4 := by omega
    simp only [P15625513201010784647.a, SequenceMachineLib.memo_apply]
    interval_cases r <;> rw [hlor, hd2, hd4, Int.ceil_eq_iff] <;> push_cast <;>
      norm_num <;> constructor <;> linarith
  have hF : ∀ n, (((7 * n + 6) / 4 : ℕ) : ℤ) = A047329.P9670378678923019251.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : n < 5
    · interval_cases n <;> simp [A047329.P9670378678923019251.a, SequenceMachineLib.rec_of_lt]
    · have hn5' : 5 ≤ n := by omega
      have hrec : A047329.P9670378678923019251.a n =
          A047329.P9670378678923019251.a (n - 1) + A047329.P9670378678923019251.a (n - 4) -
            A047329.P9670378678923019251.a (n - 5) := by
        simp only [A047329.P9670378678923019251.a]
        rw [SequenceMachineLib.rec_of_le ([1, 3, 5, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using hn5')]
        dsimp only
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
          if_pos (show n - 5 < n by omega)]
      rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
      have hA : (7 * n + 6) / 4 = (7 * (n - 4) + 6) / 4 + 7 := by omega
      have hB : (7 * (n - 1) + 6) / 4 = (7 * (n - 5) + 6) / 4 + 7 := by omega
      rw [hA, hB]
      push_cast
      ring
  intro n
  rw [hb n]
  simp only [A047329, Nat.add_sub_cancel]
  exact hF n

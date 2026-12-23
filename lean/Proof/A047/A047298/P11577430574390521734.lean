import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=6, a(4)=8` -/
theorem A047298.P11577430574390521734.correct : A047298.P11577430574390521734.Spec := by
  intro n
  have hRHS : ∀ k : ℕ, A047298 (k + 1) = ⌈(⌈(7 * (k : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ := by
    intro k
    simp [A047298, A047298.P550719812268701662.a]
  have hshift : ∀ m : ℕ,
      ⌈(⌈(7 * ((m + 4 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ =
        ⌈(⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ + 7 := by
    intro m
    have e1 : (7 * ((m + 4 : ℕ) : ℚ) + 2) / 2 =
        (7 * (m : ℚ) + 2) / 2 + ((14 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [e1, Int.ceil_add_intCast]
    have e2 : (((⌈(7 * (m : ℚ) + 2) / 2⌉ + 14 : ℤ) : ℚ) / 2) =
        ((⌈(7 * (m : ℚ) + 2) / 2⌉ : ℚ) / 2) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [e2, Int.ceil_add_intCast]
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 5
  · rw [hRHS n]
    interval_cases n <;> norm_num [P11577430574390521734.a, SequenceMachineLib.rec_of_lt]
  · have hlen : ([1, 3, 4, 6, 8] : List ℤ).length ≤ n := by
      show 5 ≤ n
      omega
    have hrec : P11577430574390521734.a n =
        P11577430574390521734.a (n - 1) + P11577430574390521734.a (n - 4) -
          P11577430574390521734.a (n - 5) := by
      have c1 : n - 1 < n := by omega
      have c2 : n - 4 < n := by omega
      have c3 : n - 5 < n := by omega
      unfold P11577430574390521734.a
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [c1, c2, c3]
    rw [hrec, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega),
      hRHS (n - 1), hRHS (n - 4), hRHS (n - 5), hRHS n]
    have hA := hshift (n - 5)
    have hB := hshift (n - 4)
    rw [show n - 5 + 4 = n - 1 by omega] at hA
    rw [show n - 4 + 4 = n by omega] at hB
    omega

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*and(n, -2)+n+3` -/
theorem A047230.P1012159875169714068.correct : A047230.P1012159875169714068.Spec := by
  unfold P1012159875169714068.Spec
  have hldiff_even : ∀ k : ℕ, Nat.ldiff (2 * k) 1 = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_ldiff]
      simp
    | succ i =>
      simp only [Nat.testBit_ldiff]
      simp only [Nat.testBit_succ]
      rw [show (2 * k) / 2 = k by omega, show (1 : ℕ) / 2 = 0 by omega]
      simp
  have hldiff_odd : ∀ k : ℕ, Nat.ldiff (2 * k + 1) 1 = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_ldiff]
      simp
    | succ i =>
      simp only [Nat.testBit_ldiff]
      simp only [Nat.testBit_succ]
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega, show (1 : ℕ) / 2 = 0 by omega]
      simp
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((Nat.ldiff m 1 : ℕ) : ℤ) := by
    intro m
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl]
    rfl
  have hf_even : ∀ k : ℕ, P1012159875169714068.a (2 * k) = 6 * (k : ℤ) + 3 := by
    intro k
    simp only [P1012159875169714068.a, SequenceMachineLib.memo_apply]
    rw [hland, hldiff_even]
    push_cast
    ring
  have hf_odd : ∀ k : ℕ, P1012159875169714068.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    simp only [P1012159875169714068.a, SequenceMachineLib.memo_apply]
    rw [hland, hldiff_odd]
    push_cast
    ring
  have hB0 : P12586353145580073766.a 0 = 3 := by
    simp only [P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hBstep : ∀ n : ℕ, 1 ≤ n →
      P12586353145580073766.a n =
        6 * ((n : ℤ) + 1) - P12586353145580073766.a (n - 1) - 5 := by
    intro n hn
    simp only [P12586353145580073766.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    dsimp only
    rw [if_pos (by omega : n - 1 < n)]
  have hmain : ∀ n : ℕ, P1012159875169714068.a n = P12586353145580073766.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        rw [hB0]
        simpa using hf_even 0
      · have hn : 1 ≤ n := by omega
        rw [hBstep n hn]
        have ih' := ih (n - 1) (by omega)
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hmod with hmod | hmod
        · have hnk : n = 2 * (n / 2) := by omega
          have hcur := hf_even (n / 2)
          rw [← hnk] at hcur
          have hprev_eq : n - 1 = 2 * ((n / 2) - 1) + 1 := by omega
          have hprev := hf_odd ((n / 2) - 1)
          rw [← hprev_eq] at hprev
          have hcast_n : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by
            exact_mod_cast hnk
          have hcast_pred : (((n / 2) - 1 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) - 1 := by
            rw [Nat.cast_sub (show 1 ≤ n / 2 by omega)]
            simp
          rw [← ih', hcur, hprev, hcast_n, hcast_pred]
          ring
        · have hnk : n = 2 * (n / 2) + 1 := by omega
          have hcur := hf_odd (n / 2)
          rw [← hnk] at hcur
          have hprev_eq : n - 1 = 2 * (n / 2) := by omega
          have hprev := hf_even (n / 2)
          rw [← hprev_eq] at hprev
          have hcast_n : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hnk
          rw [← ih', hcur, hprev, hcast_n]
          ring
  intro n
  simpa [A047230] using hmain n

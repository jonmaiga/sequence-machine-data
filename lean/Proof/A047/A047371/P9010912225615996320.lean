import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-round(xor(1, n)/4)` -/
theorem A047371.P9010912225615996320.correct : A047371.P9010912225615996320.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    show (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have s1 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx_odd : ∀ t : ℕ, Nat.xor 1 (2 * t + 1) = 2 * t := by
    intro t
    show (1 ^^^ (2 * t + 1)) = 2 * t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * t) / 2 = t := by omega
      have d2 : (2 * t + 1) / 2 = t := by omega
      have s1 : (2 * t) >>> 1 = t := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * t + 1) >>> 1 = t := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx_even' : ∀ k : ℕ, k % 2 = 0 → Nat.xor 1 k = k + 1 := by
    intro k hk
    obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    rw [ht]
    exact hx_even t
  have hx_odd' : ∀ k : ℕ, k % 2 = 1 → Nat.xor 1 k = k - 1 := by
    intro k hk
    obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    rw [ht, hx_odd t]
    omega
  have hround : ∀ k : ℕ, SequenceMachineLib.roundAway ((k : ℚ) / 4) = (((k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℚ) ≤ (k : ℚ) / 4 by positivity)]
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : 4 * ((k + 2) / 4) ≤ k + 2 := by omega
      have h1q : (4 : ℚ) * ((((k + 2) / 4 : ℕ) : ℤ) : ℚ) ≤ (k : ℚ) + 2 := by exact_mod_cast h1
      linarith
    · have h2 : k + 2 < 4 * (((k + 2) / 4) + 1) := by omega
      have h2q : (k : ℚ) + 2 < (4 : ℚ) * (((((k + 2) / 4 : ℕ) : ℤ) : ℚ) + 1) := by exact_mod_cast h2
      linarith
  have hformula : ∀ k : ℕ, A047371.P9010912225615996320.a k = 2 * (k : ℤ) - (((Nat.xor 1 k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    simp only [A047371.P9010912225615996320.a, SequenceMachineLib.memo_apply]
    rw [hround (Nat.xor 1 k)]
  simp only [A047371, Nat.add_sub_cancel]
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn5 : n < 5
  · interval_cases n <;>
      simp only [A047371.P266571998249854504.a] <;>
      rw [hformula, SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by decide)] <;>
      decide
  · have hn5' : 5 ≤ n := by omega
    have hb : A047371.P266571998249854504.a n = A047371.P266571998249854504.a (n - 1) + A047371.P266571998249854504.a (n - 4) - A047371.P266571998249854504.a (n - 5) := by
      have hlen : ([0, 2, 3, 5, 7] : List ℤ).length ≤ n := by simpa using hn5'
      have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
      have h1 : n - 1 < n := by omega
      have h4 : n - 4 < n := by omega
      have h5 : n - 5 < n := by omega
      simpa [A047371.P266571998249854504.a, h1, h4, h5] using h
    have hf : A047371.P9010912225615996320.a n = A047371.P9010912225615996320.a (n - 1) + A047371.P9010912225615996320.a (n - 4) - A047371.P9010912225615996320.a (n - 5) := by
      rw [hformula n, hformula (n - 1), hformula (n - 4), hformula (n - 5)]
      have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hpar with hnpar | hnpar
      · rw [hx_even' n hnpar, hx_odd' (n - 1) (by omega), hx_even' (n - 4) (by omega), hx_odd' (n - 5) (by omega)]
        omega
      · rw [hx_odd' n hnpar, hx_even' (n - 1) (by omega), hx_odd' (n - 4) (by omega), hx_even' (n - 5) (by omega)]
        omega
    rw [hf, hb, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]

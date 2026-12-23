import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(2*n-or(1, n+2)/4)` -/
theorem A047371.P6033257966542711686.correct : A047371.P6033257966542711686.Spec := by
  have hlor_even : ∀ t : ℕ, Nat.lor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h1 : (2 * t) / 2 = t := by omega
        have h2 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h1, h2]
        simp
  have hlor_odd : ∀ t : ℕ, Nat.lor 1 (2 * t + 1) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * t + 1)).testBit i = (2 * t + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h1 : (2 * t + 1) / 2 = t := by omega
        simp only [Nat.testBit_succ, h1]
        simp
  have hlor_shift : ∀ k : ℕ, Nat.lor 1 (k + 2 + 4) = Nat.lor 1 (k + 2) + 4 := by
    intro k
    rcases Nat.even_or_odd (k + 2) with h | h
    · obtain ⟨t, ht⟩ := h
      have ht2 : k + 2 = 2 * t := by omega
      have e : k + 2 + 4 = 2 * (t + 2) := by omega
      rw [e, hlor_even, ht2, hlor_even]
      ring
    · obtain ⟨t, ht⟩ := h
      have ht2 : k + 2 = 2 * t + 1 := ht
      have e : k + 2 + 4 = 2 * (t + 2) + 1 := by omega
      rw [e, hlor_odd, ht2, hlor_odd]
      ring
  have hfshift : ∀ k : ℕ, P6033257966542711686.a (k + 4) = P6033257966542711686.a k + 7 := by
    intro k
    have hlor := hlor_shift k
    simp only [P6033257966542711686.a, SequenceMachineLib.memo_apply]
    rw [show k + 4 + 2 = k + 2 + 4 by ring, hlor]
    push_cast
    have heq : 2 * ((k : ℚ) + 4) - ((Nat.lor 1 (k + 2) : ℚ) + 4) / 4 =
        (2 * (k : ℚ) - (Nat.lor 1 (k + 2) : ℚ) / 4) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq]
    have hle : (2 * (k : ℚ) - (Nat.lor 1 (k + 2) : ℚ) / 4) ≤
        (⌈2 * (k : ℚ) - (Nat.lor 1 (k + 2) : ℚ) / 4⌉ : ℚ) := Int.le_ceil _
    have hlt : (⌈2 * (k : ℚ) - (Nat.lor 1 (k + 2) : ℚ) / 4⌉ : ℚ) <
        (2 * (k : ℚ) - (Nat.lor 1 (k + 2) : ℚ) / 4) + 1 := Int.ceil_lt_add_one _
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [P6033257966542711686.a, SequenceMachineLib.memo_apply, A047371, P266571998249854504.a, SequenceMachineLib.rec_of_lt] <;> decide
    · have hn5 : 5 ≤ n := by omega
      have hIH : ∀ m, m < n → P6033257966542711686.a m = P266571998249854504.a m := by
        intro m hm
        have hm1 : m + 1 - 1 = m := by omega
        have h := IH m hm
        simp only [A047371, hm1] at h
        exact h
      have e_n : n + 1 - 1 = n := by omega
      simp only [A047371, e_n]
      have hb : P266571998249854504.a n =
          P266571998249854504.a (n - 1) + P266571998249854504.a (n - 4) -
            P266571998249854504.a (n - 5) := by
        have hlen : ([0, 2, 3, 5, 7] : List ℤ).length ≤ n := by
          have h5 : 5 ≤ n := by omega
          simpa using h5
        simp only [P266571998249854504.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
      rw [hb, ← hIH (n - 1) (by omega), ← hIH (n - 4) (by omega), ← hIH (n - 5) (by omega)]
      have hfn : P6033257966542711686.a n = P6033257966542711686.a (n - 4) + 7 := by
        have h := hfshift (n - 4)
        rwa [show n - 4 + 4 = n by omega] at h
      have hfn1 : P6033257966542711686.a (n - 1) = P6033257966542711686.a (n - 5) + 7 := by
        have h := hfshift (n - 5)
        rwa [show n - 5 + 4 = n - 1 by omega] at h
      rw [hfn, hfn1]
      ring

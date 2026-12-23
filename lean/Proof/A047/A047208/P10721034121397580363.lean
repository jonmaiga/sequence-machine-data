import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(xor(1, n+1)/(n+1))²]` -/
theorem A047208.P10721034121397580363.correct : A047208.P10721034121397580363.Spec := by
  intro n
  have hx_odd : ∀ m : ℕ, Nat.xor 1 (2 * m + 1) = 2 * m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ^^^ (2 * m + 1)).testBit i = (2 * m).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have h1 : (1 : ℕ) % 2 = 1 := by decide
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      have h3 : (2 * m) % 2 = 0 := by omega
      simp [Nat.testBit, h1, h2, h3]
    | succ k =>
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m) / 2 = m := by omega
      have ht1 : Nat.testBit 1 (k + 1) = false := by
        simp [Nat.testBit_succ]
      simp [Nat.testBit_succ, ht1, hdiv1, hdiv2]
  have hx_even : ∀ m : ℕ, Nat.xor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 : ℕ) ^^^ (2 * m)).testBit i = (2 * m + 1).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      have h1 : (1 : ℕ) % 2 = 1 := by decide
      have h2 : (2 * m) % 2 = 0 := by omega
      have h3 : (2 * m + 1) % 2 = 1 := by omega
      simp [Nat.testBit, h1, h2, h3]
    | succ k =>
      have hdiv1 : (2 * m) / 2 = m := by omega
      have hdiv2 : (2 * m + 1) / 2 = m := by omega
      have ht1 : Nat.testBit 1 (k + 1) = false := by
        simp [Nat.testBit_succ]
      simp [Nat.testBit_succ, ht1, hdiv1, hdiv2]
  have hxor : ∀ j : ℕ, Nat.xor 1 j = if j % 2 = 0 then j + 1 else j - 1 := by
    intro j
    by_cases h : j % 2 = 0
    · rw [if_pos h]
      have hj : j = 2 * (j / 2) := by omega
      rw [hj, hx_even]
    · rw [if_neg h]
      have hj : j = 2 * (j / 2) + 1 := by omega
      rw [hj, hx_odd]
      omega
  have hceil_two : ∀ m : ℕ, 1 ≤ m → ⌈(((m + 1 : ℕ) : ℚ) / (m : ℚ))⌉ = 2 := by
    intro m hm
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_ofNat]
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hcast : (((m + 1 : ℕ) : ℚ)) = (m : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    constructor
    · rw [lt_div_iff₀ hmpos]; linarith
    · rw [div_le_iff₀ hmpos]; linarith
  have hceil_one : ∀ m : ℕ, 2 ≤ m → ⌈(((m - 1 : ℕ) : ℚ) / (m : ℚ))⌉ = 1 := by
    intro m hm
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_one]
    have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hcast : (((m - 1 : ℕ) : ℚ)) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast]
    constructor
    · have hpos : (0 : ℚ) < ((m : ℚ) - 1) / (m : ℚ) := div_pos (by linarith) hmpos
      linarith
    · rw [div_le_iff₀ hmpos]; linarith
  have hf_odd : ∀ j : ℕ, j % 2 = 1 → P10721034121397580363.f1 j = 4 := by
    intro j hj
    have hx : Nat.xor 1 (j + 1) = (j + 1) + 1 := by
      rw [hxor (j + 1), if_pos (by omega)]
    simp only [P10721034121397580363.f1, SequenceMachineLib.memo_apply]
    rw [hx]
    have hden : ((j : ℚ) + 1) = ((j + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hden, hceil_two (j + 1) (by omega)]
    norm_num
  have hf_even : ∀ j : ℕ, j % 2 = 0 → j ≠ 0 → P10721034121397580363.f1 j = 1 := by
    intro j hj hj0
    have hx : Nat.xor 1 (j + 1) = (j + 1) - 1 := by
      rw [hxor (j + 1), if_neg (by omega)]
    simp only [P10721034121397580363.f1, SequenceMachineLib.memo_apply]
    rw [hx]
    have hden : ((j : ℚ) + 1) = ((j + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hden, hceil_one (j + 1) (by omega)]
    norm_num
  have hf0 : P10721034121397580363.f1 0 = 0 := by
    simp only [P10721034121397580363.f1, SequenceMachineLib.memo_apply]
    have hx : Nat.xor 1 (0 + 1) = 0 := by decide
    rw [hx]
    simp
  have hf1 : P10721034121397580363.f1 1 = 4 := hf_odd 1 (by decide)
  have hf_pair : ∀ n : ℕ, 2 ≤ n →
      P10721034121397580363.f1 (n - 1) + P10721034121397580363.f1 n = 5 := by
    intro n hn
    by_cases h : n % 2 = 0
    · rw [hf_odd (n - 1) (by omega), hf_even n h (by omega)]
      norm_num
    · rw [hf_even (n - 1) (by omega) (by omega), hf_odd n (by omega)]
      norm_num
  have ha0 : P10721034121397580363.a 0 = 0 := by
    simp only [P10721034121397580363.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_zero, hf0]
    norm_num
  have ha1 : P10721034121397580363.a 1 = 4 := by
    simp only [P10721034121397580363.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1]
    norm_num
  have hb0 : P14497428806713299572.a 0 = 0 := by
    simp only [P14497428806713299572.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [0, 4].length by decide)]
    decide
  have hb1 : P14497428806713299572.a 1 = 4 := by
    simp only [P14497428806713299572.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [0, 4].length by decide)]
    decide
  have hb_step : ∀ n : ℕ, 2 ≤ n →
      P14497428806713299572.a n = P14497428806713299572.a (n - 2) + 5 := by
    intro n hn
    have hrec := SequenceMachineLib.rec_of_le [0, 4] (fun n a => a (n - 2) + 5)
      (show [0, 4].length ≤ n by simpa using hn)
    simp only [P14497428806713299572.a]
    rw [hrec]
    dsimp only
    rw [if_pos (show n - 2 < n by omega)]
  have hR : ∀ n : ℕ, A047208 (n + 1) = (P14497428806713299572.a n : ℤ) := by
    intro n
    simp [A047208]
  rw [hR n]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn2 : 2 ≤ n
    · have ha_step : P10721034121397580363.a n =
          P10721034121397580363.a (n - 2) + 5 := by
        have hpair := hf_pair n hn2
        simp only [P10721034121397580363.a, SequenceMachineLib.memo_apply]
        have h1 : (∑ j ∈ Finset.range (n + 1), P10721034121397580363.f1 j) =
            (∑ j ∈ Finset.range n, P10721034121397580363.f1 j) +
              P10721034121397580363.f1 n :=
          Finset.sum_range_succ _ _
        have h2 : (∑ j ∈ Finset.range n, P10721034121397580363.f1 j) =
            (∑ j ∈ Finset.range (n - 1), P10721034121397580363.f1 j) +
              P10721034121397580363.f1 (n - 1) := by
          have h := Finset.sum_range_succ (fun j => P10721034121397580363.f1 j) (n - 1)
          rwa [show (n - 1) + 1 = n by omega] at h
        rw [h1, h2, show (n - 2) + 1 = n - 1 by omega, add_assoc, hpair]
      rw [ha_step, ih (n - 2) (by omega), hb_step n hn2]
      simp
    · have hnlt : n < 2 := by omega
      interval_cases n
      · rw [ha0, hb0]
        simp
      · rw [ha1, hb1]
        simp

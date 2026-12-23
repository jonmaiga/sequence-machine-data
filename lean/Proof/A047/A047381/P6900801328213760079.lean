import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, 2*n)/5+n-1)` -/
theorem A047381.P6900801328213760079.correct : A047381.P6900801328213760079.Spec := by
  intro n
  have hlor : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have d0 : (1 : ℕ) / 2 = 0 := rfl
        have d1 : (2 * k) / 2 = k := by omega
        have d2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, d0, d1, d2]
        simp
  have hceil : ∀ k : ℕ, ⌈(Nat.lor 1 (2 * k) : ℚ) / 5 + ((k : ℤ) - 1 : ℚ)⌉ = 7 * (k : ℤ) / 5 := by
    intro k
    rw [hlor k, Int.ceil_eq_iff]
    have h1q : (5 : ℚ) * (((7 * (k : ℤ) / 5 : ℤ) : ℚ) - 1) < 7 * (k : ℚ) - 4 := by
      exact_mod_cast (show (5 : ℤ) * ((7 * (k : ℤ) / 5) - 1) < 7 * (k : ℤ) - 4 by omega)
    have h2q : 7 * (k : ℚ) - 4 ≤ (5 : ℚ) * (((7 * (k : ℤ) / 5 : ℤ) : ℚ)) := by
      exact_mod_cast (show 7 * (k : ℤ) - 4 ≤ 5 * (7 * (k : ℤ) / 5) by omega)
    constructor <;> push_cast <;> linarith
  have pure : ∀ K : ℤ, 7 * (K - 1) / 5 + 7 * (K - 5) / 5 - 7 * (K - 6) / 5 = 7 * K / 5 := by
    intro K
    obtain ⟨t, r, hr0, hr4, hK⟩ : ∃ t r : ℤ, 0 ≤ r ∧ r < 5 ∧ K = 5 * t + r :=
      ⟨K / 5, K % 5, by omega, by omega, by omega⟩
    interval_cases r <;> rw [hK] <;> omega
  have hstep : ∀ m : ℕ, 6 ≤ m → P14519443007112795214.a m = P14519443007112795214.a (m - 1) + P14519443007112795214.a (m - 5) - P14519443007112795214.a (m - 6) := by
    intro m hm
    have hlen : ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ m := by simpa using hm
    have e1 : m - 1 < m := by omega
    have e5 : m - 5 < m := by omega
    have e6 : m - 6 < m := by omega
    simp only [P14519443007112795214.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [e1, e5, e6]
  have key : ∀ k : ℕ, P14519443007112795214.a k = 7 * (k : ℤ) / 5 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
        by_cases hk : k < 6
        · clear IH
          interval_cases k <;> norm_num [P14519443007112795214.a, SequenceMachineLib.rec_of_lt] <;> decide
        · have hk6 : 6 ≤ k := by omega
          rw [hstep k hk6, IH (k - 1) (by omega), IH (k - 5) (by omega), IH (k - 6) (by omega)]
          have c1 : (((k - 1) : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have c5 : (((k - 5) : ℕ) : ℤ) = (k : ℤ) - 5 := by omega
          have c6 : (((k - 6) : ℕ) : ℤ) = (k : ℤ) - 6 := by omega
          rw [c1, c5, c6]
          exact pure _
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P6900801328213760079.a, A047381, SequenceMachineLib.memo_apply, hn1, hceil n, key n]

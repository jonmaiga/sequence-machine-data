import Prog.A209.A2092
import Mathlib.Tactic

open SequenceMachineLib

/-! The canonical program of A209229 is the recursion `a(n) = a(T(n) mod n)` with `a(0) = 0` and `a(1) = 1`, where
`T(n) = 0 + 1 + ... + n`. `T(n) mod n` is `n/2` for an even `n` and 0 for an odd `n`, so `a(2m) = a(m)` and
`a(2m+1) = 0` for `m ≥ 1`: the value is 1 at the powers of 2 and 0 elsewhere. -/

local notation "pow2" => A209229.P14119267658822519212.a

private theorem pow2_zero : pow2 0 = 0 := by
  simp [A209229.P14119267658822519212.a, rec_of_lt]

private theorem pow2_one : pow2 1 = 1 := by
  simp [A209229.P14119267658822519212.a, rec_of_lt]

private theorem pow2_step (n : ℕ) (hn : 2 ≤ n) : pow2 n = pow2 ((∑ j ∈ Finset.range (n + 1), j) % n) := by
  have h : (∑ j ∈ Finset.range (n + 1), j) % n < n := Nat.mod_lt _ (by omega)
  simp only [A209229.P14119267658822519212.a]
  rw [rec_of_le _ _ (show ([0, 1] : List ℕ).length ≤ n by simpa using hn)]
  simp [A209229.P14119267658822519212.f1, h]

private theorem sum_mod_even (m : ℕ) (hm : 1 ≤ m) : (∑ j ∈ Finset.range (2 * m + 1), j) % (2 * m) = m := by
  have h : ∑ j ∈ Finset.range (2 * m + 1), j = m + 2 * m * m := by
    have := Finset.sum_range_id_mul_two (2 * m + 1)
    simp only [Nat.add_sub_cancel] at this
    nlinarith
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem sum_mod_odd (m : ℕ) : (∑ j ∈ Finset.range (2 * m + 1 + 1), j) % (2 * m + 1) = 0 := by
  have h : ∑ j ∈ Finset.range (2 * m + 1 + 1), j = (2 * m + 1) * (m + 1) := by
    have := Finset.sum_range_id_mul_two (2 * m + 1 + 1)
    simp only [Nat.add_sub_cancel] at this
    nlinarith
  rw [h, Nat.mul_mod_right]

private theorem pow2_eq (n : ℕ) : pow2 n = if n.isPowerOfTwo then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [pow2_zero, Nat.not_isPowerOfTwo_zero]
      · simp [pow2_one, Nat.isPowerOfTwo_one]
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hm : 1 ≤ m := by omega
        have h2 : (2 * m).isPowerOfTwo ↔ m.isPowerOfTwo := by
          constructor
          · rintro ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
          · rintro ⟨k, hk⟩
            exact ⟨k + 1, by rw [pow_succ, hk]; ring⟩
        rw [pow2_step _ h, sum_mod_even m hm, ih m (by omega)]
        simp [h2]
      · have h2 : ¬(2 * m + 1).isPowerOfTwo := by
          rintro ⟨k, hk⟩
          cases k with
          | zero => omega
          | succ k => rw [pow_succ] at hk; omega
        rw [pow2_step _ h, sum_mod_odd m, pow2_zero]
        simp [h2]

/-- The characteristic function of the powers of 2. -/
theorem A209229.anchor (n : ℕ) : A209229 n = if n.isPowerOfTwo then 1 else 0 := by
  simp only [A209229, pow2_eq]
  split <;> simp

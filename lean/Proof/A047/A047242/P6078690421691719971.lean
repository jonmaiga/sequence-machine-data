import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(C(dr(3*n), 3))]` -/
theorem A047242.P6078690421691719971.correct : A047242.P6078690421691719971.Spec := by
  intro n
  have hf1 : ∀ k, P6078690421691719971.f1 k =
      if k = 0 then 0 else if k % 3 = 1 then 1 else if k % 3 = 2 then 2 else 3 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [P6078690421691719971.f1, SequenceMachineLib.memo_apply]
      decide
    · have hkC : (k : ℤ) ≠ 0 := by exact_mod_cast hk0
      have h3C : (3 * (k : ℤ)) ≠ 0 := mul_ne_zero (by norm_num) hkC
      have hnat : (3 * (k : ℤ)).natAbs = 3 * k := by simp [Int.natAbs_mul]
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h | h | h
      · have hdr : SequenceMachineLib.digitalRoot (3 * (k : ℤ)) = 9 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg h3C, hnat]
          omega
        simp only [P6078690421691719971.f1, SequenceMachineLib.memo_apply, hdr]
        rw [if_neg hk0, if_neg (by omega), if_neg (by omega)]
        decide
      · have hdr : SequenceMachineLib.digitalRoot (3 * (k : ℤ)) = 3 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg h3C, hnat]
          omega
        simp only [P6078690421691719971.f1, SequenceMachineLib.memo_apply, hdr]
        rw [if_neg hk0, if_pos h]
        decide
      · have hdr : SequenceMachineLib.digitalRoot (3 * (k : ℤ)) = 6 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg h3C, hnat]
          omega
        simp only [P6078690421691719971.f1, SequenceMachineLib.memo_apply, hdr]
        rw [if_neg hk0, if_neg (by omega), if_pos h]
        decide
  have ha_nat : ∀ m, P6078690421691719971.a m = m + m / 3 + (2 * m) / 3 := by
    intro m
    induction m with
    | zero =>
      have h0 : P6078690421691719971.a 0 = P6078690421691719971.f1 0 := by
        simp [P6078690421691719971.a]
      rw [h0, hf1 0]
      simp
    | succ k ih =>
      have hsucc : P6078690421691719971.a (k + 1) =
          P6078690421691719971.a k + P6078690421691719971.f1 (k + 1) := by
        simp only [P6078690421691719971.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1)]
      have hcases : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
      rcases hcases with h | h | h
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        omega
      · rw [if_neg (by omega), if_pos h]
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h]
        omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hle : (m / 3) * 3 ≤ m := Nat.div_mul_le_self m 3
      exact_mod_cast hle
    · simp only [Int.cast_natCast]
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hlt : m < (m / 3 + 1) * 3 := by omega
      exact_mod_cast hlt
  rw [ha_nat n]
  simp only [A047242, A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  have h1 : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := hfloor n
  have h2 : ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ = (((2 * n) / 3 : ℕ) : ℤ) := by
    have heq : (((2 * (n + 1) : ℤ) - 2 : ℚ) / 3) = ((2 * n : ℕ) : ℚ) / 3 := by
      push_cast
      ring
    rw [heq]
    exact hfloor (2 * n)
  rw [h1, h2]
  push_cast
  ring

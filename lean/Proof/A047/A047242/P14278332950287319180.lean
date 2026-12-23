import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-floor(sqrt(n%3))` -/
theorem A047242.P14278332950287319180.correct : A047242.P14278332950287319180.Spec := by
  intro n
  simp only [P14278332950287319180.a, A047242, A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hnQ : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod n 3).symm
  have hnZ : (n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod n 3).symm
  have hf1 : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    have h3 : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast Nat.mod_lt n (by norm_num : 0 < 3)
    constructor <;> linarith [hnQ, h0, h3]
  have e : ((2 * (n + 1) : ℤ) - 2 : ℚ) = 2 * (n : ℚ) := by push_cast; ring
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with h | h | h
  · have hf2 : ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * ((n / 3 : ℕ) : ℤ) := by
      rw [e, Int.floor_eq_iff]
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hm : ((n % 3 : ℕ) : ℚ) = 0 := by rw [h]; norm_num
      constructor <;> linarith [hnQ, hm]
    have hs : Nat.sqrt (n % 3) = 0 := by rw [h]; decide
    rw [hf1, hf2, hs]
    rw [h] at hnZ
    omega
  · have hf2 : ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * ((n / 3 : ℕ) : ℤ) := by
      rw [e, Int.floor_eq_iff]
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hm : ((n % 3 : ℕ) : ℚ) = 1 := by rw [h]; norm_num
      constructor <;> linarith [hnQ, hm]
    have hs : Nat.sqrt (n % 3) = 1 := by rw [h]; decide
    rw [hf1, hf2, hs]
    rw [h] at hnZ
    omega
  · have hf2 : ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ = 2 * ((n / 3 : ℕ) : ℤ) + 1 := by
      rw [e, Int.floor_eq_iff]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      have hm : ((n % 3 : ℕ) : ℚ) = 2 := by rw [h]; norm_num
      constructor <;> linarith [hnQ, hm]
    have hs : Nat.sqrt (n % 3) = 1 := by
      rw [h]
      solve
        | norm_num
        | omega
        | exact?
    rw [hf1, hf2, hs]
    rw [h] at hnZ
    omega

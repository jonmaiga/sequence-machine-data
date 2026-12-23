import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(1-(2*or(1, n)+n))` -/
theorem A047239.P1652007530602571040.correct : A047239.P1652007530602571040.Spec := by
  intro n
  have hlor_even : ∀ k : ℕ, k % 2 = 0 → Nat.lor 1 k = k + 1 := by
    intro k hk
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| k).testBit i = (k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (1 : ℕ) % 2 = 1 := rfl
      have hm2 : (k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hm1, hk, hm2]
    | succ i =>
      have h0 : (1 : ℕ) / 2 = 0 := rfl
      have h1 : (k + 1) / 2 = k / 2 := by omega
      simp only [Nat.testBit_succ, h0, h1]
      simp
  have hlor_odd : ∀ k : ℕ, k % 2 = 1 → Nat.lor 1 k = k := by
    intro k hk
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| k).testBit i = k.testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (1 : ℕ) % 2 = 1 := rfl
      simp [Nat.testBit_zero, hm1, hk]
    | succ i =>
      have h0 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, h0]
      simp
  have hpow_even : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m) = 1 := by
    intro m
    rw [pow_mul]
    simp
  have hpow_odd : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    intro m
    rw [pow_succ, hpow_even m]
    simp
  simp only [P1652007530602571040.a, A047239,
    P15037001494177029940.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
    have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with hpar | hpar
  · have hpowval : (-1 : ℤ) ^ (n + 1) = -1 := by
      have hexp : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [hexp, hpow_odd]
    rw [hlor_even n hpar, hpowval, abs_of_nonpos]
    · push_cast
      ring
    · push_cast
      omega
  · have hpowval : (-1 : ℤ) ^ (n + 1) = 1 := by
      have hexp : n + 1 = 2 * (n / 2 + 1) := by omega
      rw [hexp, hpow_even]
    rw [hlor_odd n hpar, hpowval, abs_of_nonpos]
    · push_cast
      ring
    · push_cast
      omega

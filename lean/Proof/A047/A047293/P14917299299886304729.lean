import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-and(n, -4)/4` -/
theorem A047293.P14917299299886304729.correct : A047293.P14917299299886304729.Spec := by
  intro n
  have ht3 : ∀ j : ℕ, Nat.testBit 3 (j + 2) = false := by
    intro j
    apply Nat.testBit_eq_false_of_lt
    have hle : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hle
    omega
  have h30 : Nat.testBit 3 0 = true := by decide
  have h31 : Nat.testBit 3 1 = true := by decide
  have hldiff : ∀ m : ℕ, m.ldiff 3 = 4 * (m / 4) := by
    intro m
    have hshift : m.ldiff 3 = (m >>> 2) <<< 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i
        · rw [Nat.testBit_ldiff, h30]
          simp
        · rw [Nat.testBit_ldiff, h31]
          simp
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rw [Nat.testBit_ldiff, ht3 j]
        simp
        exact congrArg (fun k => m.testBit k) (Nat.add_comm j 2)
    rw [hshift, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    ring
  have hland : Int.land (n : ℤ) (-4) = ((4 * (n / 4) : ℕ) : ℤ) := by
    have e : Int.land (n : ℤ) (-4) = ((n.ldiff 3 : ℕ) : ℤ) := rfl
    rw [e, hldiff n]
  show (2 * n : ℚ) - (Int.land (n : ℤ) (-4) : ℚ) / 4 =
    ((⌊(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌋ : ℚ))
  set y := ⌈(7 * (n : ℚ) + 2) / 2⌉ with hy
  have hle : (7 * (n : ℚ) + 2) / 2 ≤ (y : ℚ) := by
    rw [hy]
    exact Int.le_ceil _
  have hlt : (y : ℚ) < (7 * (n : ℚ) + 2) / 2 + 1 := by
    rw [hy]
    exact Int.ceil_lt_add_one _
  have h1 : 7 * (n : ℤ) + 2 ≤ 2 * y := by
    have h' : 7 * (n : ℚ) + 2 ≤ 2 * (y : ℚ) := by linarith
    exact_mod_cast h'
  have h2 : 2 * y < 7 * (n : ℤ) + 4 := by
    have h' : 2 * (y : ℚ) < 7 * (n : ℚ) + 4 := by linarith
    exact_mod_cast h'
  have hfloor : ⌊(y : ℚ) / 2⌋ = 7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hb : 2 * (7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ)) ≤ y := by omega
      have hbq : ((2 * (7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ)) : ℤ) : ℚ) ≤ (y : ℚ) := by
        exact_mod_cast hb
      push_cast at hbq
      push_cast
      linarith
    · have hb : y < 2 * (7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ)) + 2 := by omega
      have hbq : (y : ℚ) < ((2 * (7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ)) + 2 : ℤ) : ℚ) := by
        exact_mod_cast hb
      push_cast at hbq
      push_cast
      linarith
  rw [hfloor, hland]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hnq : (n : ℚ) = 4 * ((n / 4 : ℕ) : ℚ) + ((n % 4 : ℕ) : ℚ) := by
    have h : n = 4 * (n / 4) + n % 4 := by omega
    exact_mod_cast h
  rw [hnq]
  ring

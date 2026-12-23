import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-n%3` -/
theorem A047240.P7652133456909721972.correct : A047240.P7652133456909721972.Spec := by
  intro n
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast]
      have hle : n / 3 * 3 ≤ n := by omega
      have hleQ : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast hle
      linarith
    · rw [Int.cast_natCast]
      have hlt : n < (n / 3 + 1) * 3 := by omega
      have hltQ : (n : ℚ) < (((n / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast hlt
      linarith
  show (2 * (n : ℤ)) - ((n % 3 : ℕ) : ℤ) = (n : ℤ) + 3 * ⌊(n : ℚ) / 3⌋
  rw [hfloor]
  have hmod : n % 3 + 3 * (n / 3) = n := Nat.mod_add_div n 3
  have hmodZ : ((n % 3 : ℕ) : ℤ) + 3 * ((n / 3 : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast hmod
  linarith

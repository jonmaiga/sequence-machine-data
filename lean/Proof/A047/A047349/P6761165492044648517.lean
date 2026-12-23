import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(7*n-n%3)/3` -/
theorem A047349.P6761165492044648517.correct : A047349.P6761165492044648517.Spec := by
  intro n
  have hmod : n % 3 < 3 := by omega
  have hdivmod : 3 * (n / 3) + n % 3 = n := by omega
  have hqr : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by exact_mod_cast hdivmod.symm
  have hmodq : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod
  have hmodq0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [P6761165492044648517.a, SequenceMachineLib.memo_apply, A047349, P15323562708383283295.a, Nat.add_sub_cancel]
  rw [hfloor]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  linarith

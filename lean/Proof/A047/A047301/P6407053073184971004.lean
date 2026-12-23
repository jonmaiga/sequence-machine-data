import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((lcm(4, 2*n+1)-(n+1))/5)` -/
theorem A047301.P6407053073184971004.correct : A047301.P6407053073184971004.Spec := by
  intro n
  simp only [P6407053073184971004.a, A047301, P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hcop2 : Nat.Coprime 2 (2 * n + 1) := by
    apply (Nat.prime_two.coprime_iff_not_dvd).mpr
    intro h
    obtain ⟨k, hk⟩ := h
    omega
  have hcop4 : Nat.Coprime 4 (2 * n + 1) := by
    have h := hcop2.pow_left 2
    simpa using h
  have hlcm : Nat.lcm 4 (2 * n + 1) = 4 * (2 * n + 1) := by
    have h := Nat.gcd_mul_lcm 4 (2 * n + 1)
    have hgcd : Nat.gcd 4 (2 * n + 1) = 1 := hcop4
    rw [hgcd] at h
    simpa using h
  have hnonneg : (0 : ℚ) ≤ (1 + 7 * (n : ℚ)) / 5 := by positivity
  unfold SequenceMachineLib.roundAway
  rw [if_pos hnonneg, hlcm]
  push_cast
  have hmodQ : (((7 * n + 3) % 5 : ℕ) : ℚ) + 5 * (((7 * n + 3) / 5 : ℕ) : ℚ) = 7 * (n : ℚ) + 3 := by
    have h := Nat.mod_add_div (7 * n + 3) 5
    exact_mod_cast h
  have hrleQ : (((7 * n + 3) % 5 : ℕ) : ℚ) ≤ 4 := by
    exact_mod_cast (show (7 * n + 3) % 5 ≤ 4 by omega)
  have hr0Q : (0 : ℚ) ≤ (((7 * n + 3) % 5 : ℕ) : ℚ) := by positivity
  trans (((7 * n + 3) / 5 : ℕ) : ℤ)
  · rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  · symm
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith

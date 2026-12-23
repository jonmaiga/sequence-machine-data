import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(lcm(2, 2*n+1)/3+n)` -/
theorem A047390.P8317625691034036431.correct : A047390.P8317625691034036431.Spec := by
  intro n
  simp only [P8317625691034036431.a, A047390, P16633236360033250436.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hgcd : Nat.gcd 2 (2 * n + 1) = 1 := by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    rw [Nat.gcd_rec, hmod, Nat.gcd_one_left]
  have hlcm : Nat.lcm 2 (2 * n + 1) = 2 * (2 * n + 1) := by
    have h := Nat.gcd_mul_lcm 2 (2 * n + 1)
    rw [hgcd, one_mul] at h
    exact h
  rw [hlcm]
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by
    refine ⟨n / 3, ?_⟩
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hdm := Nat.div_add_mod n 3
    omega
  · subst hk
    have e1 : ((2 * (2 * (3 * k) + 1) : ℕ) : ℚ) / 3 + ((3 * k : ℕ) : ℚ) = 7 * (k : ℚ) + 2 / 3 := by push_cast; ring
    have e2 : ((3 * k : ℕ) : ℚ) / 3 = (k : ℚ) := by push_cast; ring
    have hceil : ⌈((3 * k : ℕ) : ℚ) / 3⌉ = (k : ℤ) := by
      rw [e2, Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [e1, hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    have e1 : ((2 * (2 * (3 * k + 1) + 1) : ℕ) : ℚ) / 3 + ((3 * k + 1 : ℕ) : ℚ) = 7 * (k : ℚ) + 3 := by push_cast; ring
    have e2 : ((3 * k + 1 : ℕ) : ℚ) / 3 = (k : ℚ) + 1 / 3 := by push_cast; ring
    have hceil : ⌈((3 * k + 1 : ℕ) : ℚ) / 3⌉ = (k : ℤ) + 1 := by
      rw [e2, Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [e1, hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    have e1 : ((2 * (2 * (3 * k + 2) + 1) : ℕ) : ℚ) / 3 + ((3 * k + 2 : ℕ) : ℚ) = 7 * (k : ℚ) + 5 + 1 / 3 := by push_cast; ring
    have e2 : ((3 * k + 2 : ℕ) : ℚ) / 3 = (k : ℚ) + 2 / 3 := by push_cast; ring
    have hceil : ⌈((3 * k + 2 : ℕ) : ℚ) / 3⌉ = (k : ℤ) + 1 := by
      rw [e2, Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [e1, hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

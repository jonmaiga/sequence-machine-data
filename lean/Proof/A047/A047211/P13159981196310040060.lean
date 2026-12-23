import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(sinh(log(5*(n+1))))` -/
theorem A047211.P13159981196310040060.correct : A047211.P13159981196310040060.Spec := by
  intro n
  have hfloor : ∀ d : ℕ, 1 ≤ d →
      ⌊Real.sinh (Real.log (d : ℝ))⌋ = ⌊((d : ℤ) - 1 : ℚ) / 2⌋ := by
    intro d hd
    have hdRpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hv : Real.sinh (Real.log (d : ℝ)) = ((d : ℝ) - (d : ℝ)⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_log hdRpos, Real.exp_neg, Real.exp_log hdRpos]
    have h_inv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr hdRpos
    have h_inv_le : (d : ℝ)⁻¹ ≤ 1 := by
      by_contra hlt
      push_neg at hlt
      have hmul : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hdRpos)
      have hlt' : (d : ℝ) * 1 < (d : ℝ) * (d : ℝ)⁻¹ :=
        mul_lt_mul_of_pos_left hlt hdRpos
      linarith [hmul, hlt', hdR1]
    rcases Nat.even_or_odd d with hev | hod
    · obtain ⟨k, hk⟩ := hev
      have hd_eqR : (d : ℝ) = 2 * (k : ℝ) := by
        rw [hk]
        push_cast
        ring
      have hval : (((d : ℤ) - 1 : ℚ) / 2) = (k : ℚ) - 1 / 2 := by
        rw [hk]
        push_cast
        ring
      have hRHS : ⌊((d : ℤ) - 1 : ℚ) / 2⌋ = (k : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [hval]
          push_cast
          linarith
        · rw [hval]
          push_cast
          linarith
      rw [hRHS, hv, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith [hd_eqR, h_inv_le]
      · push_cast
        linarith [hd_eqR, h_inv_pos]
    · obtain ⟨k, hk⟩ := hod
      have hd_eqR : (d : ℝ) = 2 * (k : ℝ) + 1 := by
        rw [hk]
        push_cast
        ring
      have hval : (((d : ℤ) - 1 : ℚ) / 2) = (k : ℚ) := by
        rw [hk]
        push_cast
        ring
      have hRHS : ⌊((d : ℤ) - 1 : ℚ) / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [hval]
          push_cast
          linarith
        · rw [hval]
          push_cast
          linarith
      rw [hRHS, hv, Int.floor_eq_iff]
      constructor
      · push_cast
        linarith [hd_eqR, h_inv_le]
      · push_cast
        linarith [hd_eqR, h_inv_pos]
  have htarget : A047211 (n + 1) = ⌊((5 * (n + 1) : ℤ) - 1 : ℚ) / 2⌋ := by
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hR : ((5 * (n + 1) : ℕ) : ℝ) = (5 * (n + 1) : ℝ) := by
    push_cast
    ring
  have hQ : (((5 * (n + 1) : ℕ) : ℤ) - 1 : ℚ) / 2 =
      ((5 * (n + 1) : ℤ) - 1 : ℚ) / 2 := by
    push_cast
    ring
  have h := hfloor (5 * (n + 1)) (by omega)
  rw [hR, hQ] at h
  simp only [P13159981196310040060.a, SequenceMachineLib.memo_apply]
  rw [htarget]
  exact h

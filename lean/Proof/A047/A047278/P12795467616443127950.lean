import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-3)` with `a(0)=1, a(1)=2, a(2)=6` -/
theorem A047278.P12795467616443127950.correct : A047278.P12795467616443127950.Spec := by
  have hcos0 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have harg : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin0 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have harg : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos1 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have harg : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin1 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have harg : (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_three]
  have hsqrt_mul : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hprod0 : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    calc (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2)
        = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 6 := by
        rw [hsqrt_mul]
        norm_num
  have hprod1 : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    calc (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2))
        = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
      _ = -6 := by
        rw [hsqrt_mul]
        norm_num
  have hP0 : A047278.P9168122148482022948.a 0 = 1 := by
    unfold A047278.P9168122148482022948.a
    simp only [SequenceMachineLib.memo_apply]
    have harg0 : (2 : ℝ) * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3
        = 2 * Real.pi / 3 := by push_cast <;> ring
    rw [harg0, hcos0, hsin0, hprod0]
    norm_num
  have hP1 : A047278.P9168122148482022948.a 1 = 2 := by
    unfold A047278.P9168122148482022948.a
    simp only [SequenceMachineLib.memo_apply]
    have harg1 : (2 : ℝ) * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3
        = 4 * Real.pi / 3 := by push_cast <;> ring
    rw [harg1, hcos1, hsin1, hprod1]
    norm_num
  have hP2 : A047278.P9168122148482022948.a 2 = 6 := by
    unfold A047278.P9168122148482022948.a
    simp only [SequenceMachineLib.memo_apply]
    have harg2 : (2 : ℝ) * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3
        = 2 * Real.pi := by push_cast <;> ring
    rw [harg2, Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hshift : ∀ k, A047278.P9168122148482022948.a (k + 3)
      = A047278.P9168122148482022948.a k + 7 := by
    intro k
    unfold A047278.P9168122148482022948.a
    simp only [SequenceMachineLib.memo_apply]
    have harg : (2 : ℝ) * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3
        = (2 : ℝ) * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
      push_cast <;> ring
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast
    ring
  have hP_nonneg : ∀ k, 0 ≤ A047278.P9168122148482022948.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · rw [hP0]
          norm_num
        · rw [hP1]
          norm_num
        · rw [hP2]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        rw [hshift m]
        have hm := ih m (by omega)
        linarith
  have hround_int : ∀ z : ℤ, 0 ≤ z →
      SequenceMachineLib.roundAway (z : ℝ) = z := by
    intro z hz
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast hz), Int.floor_eq_iff]
    constructor
    · linarith
    · linarith
  have hround_add7 : ∀ x : ℝ, 0 ≤ x →
      SequenceMachineLib.roundAway (x + 7)
        = SequenceMachineLib.roundAway x + 7 := by
    intro x hx
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ x + 7 by linarith), if_pos hx]
    have hfloor : ⌊x + 7 + 1 / 2⌋ = ⌊x + 1 / 2⌋ + 7 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        have hle := Int.floor_le (x + 1 / 2)
        linarith
      · push_cast
        have hlt := Int.lt_floor_add_one (x + 1 / 2)
        linarith
    rw [hfloor]
  have hA : ∀ k, A047278 (k + 1)
      = SequenceMachineLib.roundAway (A047278.P9168122148482022948.a k) := by
    intro k
    unfold A047278
    simp
  have ha0 : A047278.P12795467616443127950.a 0 = 1 := by
    unfold A047278.P12795467616443127950.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([1, 2, 6] : List ℕ).length by norm_num)] <;> decide
  have ha1 : A047278.P12795467616443127950.a 1 = 2 := by
    unfold A047278.P12795467616443127950.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([1, 2, 6] : List ℕ).length by norm_num)] <;> decide
  have ha2 : A047278.P12795467616443127950.a 2 = 6 := by
    unfold A047278.P12795467616443127950.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([1, 2, 6] : List ℕ).length by norm_num)] <;> decide
  have ha_step : ∀ m, A047278.P12795467616443127950.a (m + 3)
      = 7 + A047278.P12795467616443127950.a m := by
    intro m
    unfold A047278.P12795467616443127950.a
    have hlen : ([1, 2, 6] : List ℕ).length ≤ m + 3 := by
      show (3 : ℕ) ≤ m + 3
      omega
    have hm : m < m + 3 := by omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n]
    by_cases hn : n < 3
    · interval_cases n
      · rw [ha0, hP0]
        simpa using (hround_int 1 (by norm_num)).symm
      · rw [ha1, hP1]
        simpa using (hround_int 2 (by norm_num)).symm
      · rw [ha2, hP2]
        simpa using (hround_int 6 (by norm_num)).symm
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [ha_step m, hshift m, hround_add7 _ (hP_nonneg m)]
      have ihm := ih m (by omega)
      rw [hA m] at ihm
      rw [← ihm]
      push_cast
      ring

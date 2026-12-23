import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A016789(n)-A130727(n)` -/
theorem A047278.P7487517490522921167.correct : A047278.P7487517490522921167.Spec := by
  show ∀ n, P7487517490522921167.a n = A047278 (n + 1)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hP : ∀ m, P7487517490522921167.a m = A016789 m - A130727 m := by
      intro m
      simp only [P7487517490522921167.a, SequenceMachineLib.memo_apply]
    have h16 : ∀ m, A016789 m = 3 * (m : ℤ) + 2 := by
      intro m
      unfold A016789 A016789.P8277564872725303677.a
      simp only [SequenceMachineLib.memo_apply]
      push_cast
      ring
    have h130_3 : ∀ m, A130727 (m + 3) = A130727 m + 2 := by
      intro m
      have h3 : A130727.P13789160544353432.f1 (m + 1) + A130727.P13789160544353432.f1 (m + 1 + 1) + A130727.P13789160544353432.f1 (m + 1 + 1 + 1) = 2 := by
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt3 := Nat.mod_lt m (show 0 < 3 by norm_num)
          omega
        unfold A130727.P13789160544353432.f1
        simp only [SequenceMachineLib.memo_apply]
        rcases hmod with h | h | h
        · rw [show (m + 1) % 3 = 1 by omega, show (m + 1 + 1) % 3 = 2 by omega, show (m + 1 + 1 + 1) % 3 = 0 by omega]
          norm_num
        · rw [show (m + 1) % 3 = 2 by omega, show (m + 1 + 1) % 3 = 0 by omega, show (m + 1 + 1 + 1) % 3 = 1 by omega]
          norm_num
        · rw [show (m + 1) % 3 = 0 by omega, show (m + 1 + 1) % 3 = 1 by omega, show (m + 1 + 1 + 1) % 3 = 2 by omega]
          norm_num
      unfold A130727 A130727.P13789160544353432.a
      simp only [SequenceMachineLib.memo_apply]
      rw [show m + 3 + 1 = m + 1 + 1 + 1 + 1 by omega]
      simp only [Finset.sum_range_succ]
      linarith [h3]
    have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hR0 : A047278.P9168122148482022948.a 0 = 1 := by
      have hc : Real.cos ((2 * (((0 : ℕ) : ℝ) + 1)) * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show ((2 * (((0 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hs : Real.sin ((2 * (((0 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show ((2 * (((0 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hterm : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
        calc (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
          _ = 6 := by rw [hsqrt]; norm_num
      unfold A047278.P9168122148482022948.a
      simp only [SequenceMachineLib.memo_apply]
      rw [hc, hs, hterm]
      norm_num
    have hR1 : A047278.P9168122148482022948.a 1 = 2 := by
      have hc : Real.cos ((2 * (((1 : ℕ) : ℝ) + 1)) * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show ((2 * (((1 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring
      have hs : Real.sin ((2 * (((1 : ℕ) : ℝ) + 1)) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [show ((2 * (((1 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
        ring
      have hterm : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
        calc (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
          _ = -6 := by rw [hsqrt]; norm_num
      unfold A047278.P9168122148482022948.a
      simp only [SequenceMachineLib.memo_apply]
      rw [hc, hs, hterm]
      norm_num
    have hR2 : A047278.P9168122148482022948.a 2 = 6 := by
      have hc : Real.cos ((2 * (((2 : ℕ) : ℝ) + 1)) * Real.pi / 3) = 1 := by
        rw [show ((2 * (((2 : ℕ) : ℝ) + 1)) * Real.pi / 3) = 2 * Real.pi by push_cast; ring, Real.cos_two_pi]
      have hs : Real.sin ((2 * (((2 : ℕ) : ℝ) + 1)) * Real.pi / 3) = 0 := by
        rw [show ((2 * (((2 : ℕ) : ℝ) + 1)) * Real.pi / 3) = 2 * Real.pi by push_cast; ring, Real.sin_two_pi]
      unfold A047278.P9168122148482022948.a
      simp only [SequenceMachineLib.memo_apply]
      rw [hc, hs]
      norm_num
    have hRstep : ∀ k, A047278.P9168122148482022948.a (k + 3) = A047278.P9168122148482022948.a k + 7 := by
      intro k
      have hcos : Real.cos ((2 * (((k + 3 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.cos ((2 * ((k : ℝ) + 1)) * Real.pi / 3) := by
        rw [show ((2 * (((k + 3 : ℕ) : ℝ) + 1)) * Real.pi / 3) = ((2 * ((k : ℝ) + 1)) * Real.pi / 3) + 2 * Real.pi by push_cast; ring, Real.cos_add_two_pi]
      have hsin : Real.sin ((2 * (((k + 3 : ℕ) : ℝ) + 1)) * Real.pi / 3) = Real.sin ((2 * ((k : ℝ) + 1)) * Real.pi / 3) := by
        rw [show ((2 * (((k + 3 : ℕ) : ℝ) + 1)) * Real.pi / 3) = ((2 * ((k : ℝ) + 1)) * Real.pi / 3) + 2 * Real.pi by push_cast; ring, Real.sin_add_two_pi]
      unfold A047278.P9168122148482022948.a
      simp only [SequenceMachineLib.memo_apply]
      rw [hcos, hsin]
      push_cast
      ring
    have hRnonneg : ∀ m, 0 ≤ A047278.P9168122148482022948.a m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases hm : m < 3
        · interval_cases m <;> simp [hR0, hR1, hR2]
        · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
          rw [hRstep k]
          have hk := ih k (by omega)
          linarith
    have hround_add7 : ∀ k, SequenceMachineLib.roundAway (A047278.P9168122148482022948.a k + 7) = SequenceMachineLib.roundAway (A047278.P9168122148482022948.a k) + 7 := by
      intro k
      have hk := hRnonneg k
      unfold SequenceMachineLib.roundAway
      rw [if_pos (show (0 : ℝ) ≤ A047278.P9168122148482022948.a k + 7 by linarith), if_pos hk]
      rw [show A047278.P9168122148482022948.a k + 7 + 1 / 2 = (A047278.P9168122148482022948.a k + 1 / 2) + ((7 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
    have h47step : ∀ k, A047278 (k + 3 + 1) = A047278 (k + 1) + 7 := by
      intro k
      unfold A047278
      rw [show k + 3 + 1 - 1 = k + 3 by omega, show k + 1 - 1 = k by omega, hRstep k, hround_add7 k]
    by_cases hn : n < 3
    · interval_cases n <;> norm_num [hP, h16, A047278, hR0, hR1, hR2, SequenceMachineLib.roundAway, A130727, A130727.P13789160544353432.a, A130727.P13789160544353432.f1, Finset.sum_range_succ]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [hP (k + 3), h47step k, ← ih k (by omega), hP k, h16 (k + 3), h16 k, h130_3 k]
      push_cast
      ring

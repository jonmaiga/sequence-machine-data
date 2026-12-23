import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^(2-(n+1)%3)]-1` -/
theorem A047278.P17296180097310727697.correct : A047278.P17296180097310727697.Spec := by
  unfold P17296180097310727697.Spec
  intro n
  have hround_int : ∀ k : ℤ, 0 ≤ k → SequenceMachineLib.roundAway (k : ℝ) = k := by
    intro k hk
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have key : ∀ n, (P17296180097310727697.a n = (A047278 (n + 1) : ℚ) ∧ 0 ≤ P9168122148482022948.a n) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 3
      · interval_cases m
        · have hcos0 : Real.cos (2 * ((0 : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
            have e0 : (2 * ((0 : ℝ) + 1) * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 := by ring
            rw [e0]
            have e : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
            rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
          have hsin0 : Real.sin (2 * ((0 : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
            have e0 : (2 * ((0 : ℝ) + 1) * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 := by ring
            rw [e0]
            have e : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
            rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
          have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          have hT0 : P9168122148482022948.a 0 = 1 := by
            simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
            push_cast
            linear_combination (6 / 9 : ℝ) * hcos0 + ((4 * Real.sqrt 3) / 9 : ℝ) * hsin0 + (2 / 9 : ℝ) * hsqrt
          have ha0 : P17296180097310727697.a 0 = 1 := by
            norm_num [P17296180097310727697.a, P17296180097310727697.f1, Finset.sum_range_succ, Finset.sum_range_zero]
          have hA0 : A047278 (0 + 1) = 1 := by
            unfold A047278
            simp only [Nat.add_sub_cancel]
            rw [hT0]
            have h := hround_int 1 (by norm_num)
            simpa using h
          refine ⟨?_, ?_⟩
          · simp [ha0, hA0]
          · rw [hT0]
            norm_num
        · have hcos1 : Real.cos (2 * ((1 : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
            have e0 : (2 * ((1 : ℝ) + 1) * Real.pi / 3 : ℝ) = 4 * Real.pi / 3 := by ring
            rw [e0]
            have e : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
            rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
          have hsin1 : Real.sin (2 * ((1 : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
            have e0 : (2 * ((1 : ℝ) + 1) * Real.pi / 3 : ℝ) = 4 * Real.pi / 3 := by ring
            rw [e0]
            have e : (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi := by ring
            rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
          have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          have hT1 : P9168122148482022948.a 1 = 2 := by
            simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
            push_cast
            linear_combination (6 / 9 : ℝ) * hcos1 + ((4 * Real.sqrt 3) / 9 : ℝ) * hsin1 - (2 / 9 : ℝ) * hsqrt
          have ha1 : P17296180097310727697.a 1 = 2 := by
            norm_num [P17296180097310727697.a, P17296180097310727697.f1, Finset.sum_range_succ, Finset.sum_range_zero]
          have hA1 : A047278 (1 + 1) = 2 := by
            unfold A047278
            simp only [Nat.add_sub_cancel]
            rw [hT1]
            have h := hround_int 2 (by norm_num)
            simpa using h
          refine ⟨?_, ?_⟩
          · simp [ha1, hA1]
          · rw [hT1]
            norm_num
        · have hcos2 : Real.cos (2 * ((2 : ℝ) + 1) * Real.pi / 3) = 1 := by
            have e0 : (2 * ((2 : ℝ) + 1) * Real.pi / 3 : ℝ) = 2 * Real.pi := by ring
            rw [e0, Real.cos_two_pi]
          have hsin2 : Real.sin (2 * ((2 : ℝ) + 1) * Real.pi / 3) = 0 := by
            have e0 : (2 * ((2 : ℝ) + 1) * Real.pi / 3 : ℝ) = 2 * Real.pi := by ring
            rw [e0, Real.sin_two_pi]
          have hT2 : P9168122148482022948.a 2 = 6 := by
            simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
            push_cast
            linear_combination (6 / 9 : ℝ) * hcos2 + ((4 * Real.sqrt 3) / 9 : ℝ) * hsin2
          have ha2 : P17296180097310727697.a 2 = 6 := by
            norm_num [P17296180097310727697.a, P17296180097310727697.f1, Finset.sum_range_succ, Finset.sum_range_zero]
          have hA2 : A047278 (2 + 1) = 6 := by
            unfold A047278
            simp only [Nat.add_sub_cancel]
            rw [hT2]
            have h := hround_int 6 (by norm_num)
            simpa using h
          refine ⟨?_, ?_⟩
          · simp [ha2, hA2]
          · rw [hT2]
            norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        have ihk := ih k (by omega)
        obtain ⟨ihak, ihpos⟩ := ihk
        have hf : P17296180097310727697.f1 (k + 1) + P17296180097310727697.f1 (k + 2) + P17296180097310727697.f1 (k + 3) = 7 := by
          have hmod : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by
            have h : (k + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hmod with h | h | h
          · have e1 : (k + 1 + 1) % 3 = 1 := by omega
            have e2 : (k + 2 + 1) % 3 = 2 := by omega
            have e3 : (k + 3 + 1) % 3 = 0 := by omega
            simp only [P17296180097310727697.f1, SequenceMachineLib.memo_apply, e1, e2, e3]
            norm_num
          · have e1 : (k + 1 + 1) % 3 = 2 := by omega
            have e2 : (k + 2 + 1) % 3 = 0 := by omega
            have e3 : (k + 3 + 1) % 3 = 1 := by omega
            simp only [P17296180097310727697.f1, SequenceMachineLib.memo_apply, e1, e2, e3]
            norm_num
          · have e1 : (k + 1 + 1) % 3 = 0 := by omega
            have e2 : (k + 2 + 1) % 3 = 1 := by omega
            have e3 : (k + 3 + 1) % 3 = 2 := by omega
            simp only [P17296180097310727697.f1, SequenceMachineLib.memo_apply, e1, e2, e3]
            norm_num
        have ha : P17296180097310727697.a (k + 3) = P17296180097310727697.a k + 7 := by
          simp only [P17296180097310727697.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
          linarith [hf]
        have hcos_eq : Real.cos (2 * ((k : ℝ) + 3 + 1) * Real.pi / 3) = Real.cos (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
          have e : (2 * ((k : ℝ) + 3 + 1) * Real.pi / 3 : ℝ) = 2 * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.cos_add_two_pi]
        have hsin_eq : Real.sin (2 * ((k : ℝ) + 3 + 1) * Real.pi / 3) = Real.sin (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
          have e : (2 * ((k : ℝ) + 3 + 1) * Real.pi / 3 : ℝ) = 2 * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by ring
          rw [e, Real.sin_add_two_pi]
        have hT : P9168122148482022948.a (k + 3) = P9168122148482022948.a k + 7 := by
          simp only [P9168122148482022948.a, SequenceMachineLib.memo_apply]
          push_cast
          linear_combination (6 / 9 : ℝ) * hcos_eq + ((4 * Real.sqrt 3) / 9 : ℝ) * hsin_eq
        have hround_shift : SequenceMachineLib.roundAway (P9168122148482022948.a k + 7) = SequenceMachineLib.roundAway (P9168122148482022948.a k) + 7 := by
          unfold SequenceMachineLib.roundAway
          rw [if_pos (show (0 : ℝ) ≤ P9168122148482022948.a k + 7 by linarith), if_pos ihpos]
          have e : P9168122148482022948.a k + 7 + 1 / 2 = (P9168122148482022948.a k + 1 / 2) + ((7 : ℤ) : ℝ) := by
            push_cast
            ring
          rw [e, Int.floor_add_intCast]
        have hA : A047278 (k + 3 + 1) = A047278 (k + 1) + 7 := by
          simp only [A047278, Nat.add_sub_cancel]
          rw [hT, hround_shift]
        refine ⟨?_, ?_⟩
        · rw [ha, hA]
          push_cast
          rw [ihak]
        · rw [hT]
          linarith
  exact (key n).1

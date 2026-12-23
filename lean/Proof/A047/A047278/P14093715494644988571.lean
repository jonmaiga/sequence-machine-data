import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=2` -/
theorem A047278.P14093715494644988571.correct : A047278.P14093715494644988571.Spec := by
  have hf_step : ∀ n : ℕ, 4 ≤ n →
      P14093715494644988571.f1 n = P14093715494644988571.f1 (n - 3) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have hlen : ([1, 1, 4, 2] : List ℕ).length ≤ n := hn
    unfold P14093715494644988571.f1
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hf0 : P14093715494644988571.f1 0 = 1 := by
    norm_num [P14093715494644988571.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : P14093715494644988571.f1 1 = 1 := by
    norm_num [P14093715494644988571.f1, SequenceMachineLib.rec_of_lt]
  have hf2 : P14093715494644988571.f1 2 = 4 := by
    norm_num [P14093715494644988571.f1, SequenceMachineLib.rec_of_lt]
  have hf3 : P14093715494644988571.f1 3 = 2 := by
    norm_num [P14093715494644988571.f1, SequenceMachineLib.rec_of_lt]
  have hf4 : P14093715494644988571.f1 4 = 1 := by
    simpa [hf1] using hf_step 4 (by norm_num)
  have hf5 : P14093715494644988571.f1 5 = 4 := by
    simpa [hf2] using hf_step 5 (by norm_num)
  have htrio : ∀ m : ℕ, 1 ≤ m →
      P14093715494644988571.f1 m + P14093715494644988571.f1 (m + 1) +
        P14093715494644988571.f1 (m + 2) = 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm4 : m < 4
      · interval_cases m <;> simp [hf1, hf2, hf3, hf4, hf5]
      · have e_m : P14093715494644988571.f1 m =
            P14093715494644988571.f1 (m - 3) := hf_step m (by omega)
        have e_m1 : P14093715494644988571.f1 (m + 1) =
            P14093715494644988571.f1 (m - 2) := by
          have h := hf_step (m + 1) (by omega)
          have e : m + 1 - 3 = m - 2 := by omega
          rw [e] at h
          exact h
        have e_m2 : P14093715494644988571.f1 (m + 2) =
            P14093715494644988571.f1 (m - 1) := by
          have h := hf_step (m + 2) (by omega)
          have e : m + 2 - 3 = m - 1 := by omega
          rw [e] at h
          exact h
        have ih3 := ih (m - 3) (by omega) (by omega)
        have e1 : m - 3 + 1 = m - 2 := by omega
        have e2 : m - 3 + 2 = m - 1 := by omega
        rw [e1, e2] at ih3
        rw [e_m, e_m1, e_m2]
        exact ih3
  have hsum : ∀ k : ℕ, P14093715494644988571.a (k + 1) =
      P14093715494644988571.a k + P14093715494644988571.f1 (k + 1) := by
    intro k
    simp only [P14093715494644988571.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_period : ∀ k : ℕ, P14093715494644988571.a (k + 3) =
      P14093715494644988571.a k + 7 := by
    intro k
    have s3 := hsum (k + 2)
    have s2 := hsum (k + 1)
    have s1 := hsum k
    have e3 : k + 2 + 1 = k + 3 := by omega
    have e2 : k + 1 + 1 = k + 2 := by omega
    rw [e3] at s3
    rw [e2] at s2
    have tr := htrio (k + 1) (by omega)
    have et1 : k + 1 + 1 = k + 2 := by omega
    have et2 : k + 1 + 2 = k + 3 := by omega
    rw [et1, et2] at tr
    omega
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hB0 : A047278.P9168122148482022948.a 0 = 1 := by
    have hc : Real.cos (2 * ((0 : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
      have e : (2 : ℝ) * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
      rw [e]
      have e2 : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e2, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (2 * ((0 : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have e : (2 : ℝ) * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
      rw [e]
      have e2 : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e2, Real.sin_pi_sub, Real.sin_pi_div_three]
    simp only [A047278.P9168122148482022948.a,
      SequenceMachineLib.memo_apply]
    push_cast
    rw [hc, hs]
    linear_combination (2 / 9 : ℝ) * hsqrt
  have hB1 : A047278.P9168122148482022948.a 1 = 2 := by
    have hc : Real.cos (2 * ((1 : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
      have e : (2 : ℝ) * ((1 : ℝ) + 1) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    have hs : Real.sin (2 * ((1 : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have e : (2 : ℝ) * ((1 : ℝ) + 1) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
    simp only [A047278.P9168122148482022948.a,
      SequenceMachineLib.memo_apply]
    push_cast
    rw [hc, hs]
    linear_combination (-2 / 9 : ℝ) * hsqrt
  have hB2 : A047278.P9168122148482022948.a 2 = 6 := by
    have hc : Real.cos (2 * ((2 : ℝ) + 1) * Real.pi / 3) = 1 := by
      have e : (2 : ℝ) * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
      rw [e, Real.cos_two_pi]
    have hs : Real.sin (2 * ((2 : ℝ) + 1) * Real.pi / 3) = 0 := by
      have e : (2 : ℝ) * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
      rw [e, Real.sin_two_pi]
    simp only [A047278.P9168122148482022948.a,
      SequenceMachineLib.memo_apply]
    push_cast
    rw [hc, hs]
    norm_num
  have hB_period : ∀ k : ℕ,
      A047278.P9168122148482022948.a (k + 3) =
        A047278.P9168122148482022948.a k + 7 := by
    intro k
    have hc : Real.cos (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.cos_add_two_pi]
    have hs : Real.sin (2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * ((k : ℝ) + 1) * Real.pi / 3) := by
      have e : 2 * (((k + 3 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * ((k : ℝ) + 1) * Real.pi / 3 + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add_two_pi]
    simp only [A047278.P9168122148482022948.a,
      SequenceMachineLib.memo_apply]
    rw [hc, hs]
    push_cast
    ring
  have keyR : ∀ n : ℕ, (P14093715494644988571.a n : ℝ) =
      A047278.P9168122148482022948.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;>
          simp [P14093715494644988571.a, Finset.sum_range_succ,
            hf0, hf1, hf2, hB0, hB1, hB2]
      · have ih3 := ih (n - 3) (by omega)
        have ha3 : P14093715494644988571.a n =
            P14093715494644988571.a (n - 3) + 7 := by
          have h := ha_period (n - 3)
          have e : n - 3 + 3 = n := by omega
          rw [e] at h
          exact h
        have hB3 : A047278.P9168122148482022948.a n =
            A047278.P9168122148482022948.a (n - 3) + 7 := by
          have h := hB_period (n - 3)
          have e : n - 3 + 3 = n := by omega
          rw [e] at h
          exact h
        have hacast : (P14093715494644988571.a n : ℝ) =
            (P14093715494644988571.a (n - 3) : ℝ) + 7 := by
          simp [ha3]
        rw [hacast, ih3, hB3]
  have hround_int : ∀ m : ℤ, 0 ≤ m →
      SequenceMachineLib.roundAway (m : ℝ) = m := by
    intro m hm
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast hm)]
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  intro n
  have hk := keyR n
  have hBn : A047278.P9168122148482022948.a n =
      ((P14093715494644988571.a n : ℤ) : ℝ) := by
    push_cast
    exact hk.symm
  have hr := hround_int (P14093715494644988571.a n : ℤ) (by positivity)
  have hA : A047278 (n + 1) =
      SequenceMachineLib.roundAway
        (A047278.P9168122148482022948.a n) := by
    have e : n + 1 - 1 = n := by omega
    unfold A047278
    rw [e]
  rw [hA, hBn, hr]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-A047339(n+1))` -/
theorem A047354.P17479820878878291692.correct : A047354.P17479820878878291692.Spec := by
  have hBrecU : ∀ n, 4 ≤ n → A047339.P14315633760646662671.a n = A047339.P14315633760646662671.a (n - 1) + A047339.P14315633760646662671.a (n - 3) - A047339.P14315633760646662671.a (n - 4) := by
    intro n hn
    unfold A047339.P14315633760646662671.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simp [h1, h2, h3]
  have hB0 : A047339.P14315633760646662671.a 0 = 2 := by
    simp [A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047339.P14315633760646662671.a 1 = 3 := by
    simp [A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hB2 : A047339.P14315633760646662671.a 2 = 4 := by
    simp [A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hB3 : A047339.P14315633760646662671.a 3 = 9 := by
    simp [A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hB4 : A047339.P14315633760646662671.a 4 = 10 := by
    rw [hBrecU 4 (by norm_num)]
    norm_num [hB3, hB1, hB0]
  have hB5 : A047339.P14315633760646662671.a 5 = 11 := by
    rw [hBrecU 5 (by norm_num)]
    norm_num [hB4, hB2, hB1]
  have hB6 : A047339.P14315633760646662671.a 6 = 16 := by
    rw [hBrecU 6 (by norm_num)]
    norm_num [hB5, hB3, hB2]
  have hBstep3 : ∀ n, 3 ≤ n → A047339.P14315633760646662671.a n = A047339.P14315633760646662671.a (n - 3) + 7 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      intro hn
      by_cases hn7 : n < 7
      · interval_cases n <;> norm_num [hB0, hB1, hB2, hB3, hB4, hB5, hB6]
      · push_neg at hn7
        have ih := IH (n - 1) (by omega) (by omega)
        have e : n - 1 - 3 = n - 4 := by omega
        rw [e] at ih
        rw [hBrecU n (by omega), ih]
        ring
  have hBge2 : ∀ n, 2 ≤ A047339.P14315633760646662671.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [hB0, hB1, hB2]
      · push_neg at hn
        rw [hBstep3 n hn]
        have ih := IH (n - 3) (by omega)
        omega
  have hC0 : A047354.P2490861339891534541.a 0 = 0 := by
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply, Nat.cast_zero]
    have hangle : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hangle]
    simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring_nf
    simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have hC1 : A047354.P2490861339891534541.a 1 = 1 := by
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply, Nat.cast_one]
    have hangle : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [hangle]
    simp only [Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring_nf
    simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have hC2 : A047354.P2490861339891534541.a 2 = 2 := by
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply, Nat.cast_ofNat]
    have hangle : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [hangle]
    simp only [Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring
  have hCshift : ∀ t : ℕ, A047354.P2490861339891534541.a (t + 3) = A047354.P2490861339891534541.a t + 7 := by
    intro t
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply]
    push_cast
    have hangle : 2 * ((t : ℝ) + 3 + 1) * Real.pi / 3 = (2 * ((t : ℝ) + 1) * Real.pi / 3) + 2 * Real.pi := by ring
    rw [hangle, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  have hsqrt_le : Real.sqrt 3 ≤ 2 := by
    have h : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h4] at h
  have hCnonneg2 : ∀ t : ℕ, 2 ≤ t → 0 ≤ A047354.P2490861339891534541.a t := by
    intro t ht
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply]
    push_cast
    set θ := 2 * ((t : ℝ) + 1) * Real.pi / 3 with hθ
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
    have hprod : (-2 : ℝ) ≤ Real.sqrt 3 * Real.sin θ := by
      have h1 : Real.sqrt 3 * (-1) ≤ Real.sqrt 3 * Real.sin θ := mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg 3)
      linarith
    refine div_nonneg ?_ (by norm_num)
    linarith [hcos, hprod, htR, hsqrt_le]
  have hCnonneg : ∀ t : ℕ, 0 ≤ A047354.P2490861339891534541.a t := by
    intro t
    by_cases ht : 2 ≤ t
    · exact hCnonneg2 t ht
    · have ht2 : t < 2 := by omega
      interval_cases t
      · simp [hC0]
      · simp [hC1]
  have hRoundInt : ∀ m : ℤ, 0 ≤ m → SequenceMachineLib.roundAway (m : ℝ) = m := by
    intro m hm
    unfold SequenceMachineLib.roundAway
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [if_pos hmR, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hr0 : SequenceMachineLib.roundAway (0 : ℝ) = 0 := by
    simpa using hRoundInt 0 (by norm_num)
  have hr1 : SequenceMachineLib.roundAway (1 : ℝ) = 1 := by
    simpa using hRoundInt 1 (by norm_num)
  have hr2 : SequenceMachineLib.roundAway (2 : ℝ) = 2 := by
    simpa using hRoundInt 2 (by norm_num)
  have hA1 : A047354 1 = 0 := by
    unfold A047354
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a 0) = 0
    rw [hC0, hr0]
  have hA2 : A047354 2 = 1 := by
    unfold A047354
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a 1) = 1
    rw [hC1, hr1]
  have hA3 : A047354 3 = 2 := by
    unfold A047354
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a 2) = 2
    rw [hC2, hr2]
  have hAv1 : A047339 1 = 2 := by
    simp [A047339, A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hAv2 : A047339 2 = 3 := by
    simp [A047339, A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hAv3 : A047339 3 = 4 := by
    simp [A047339, A047339.P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
  have hRoundAdd7 : ∀ x : ℝ, 0 ≤ x → SequenceMachineLib.roundAway (x + 7) = SequenceMachineLib.roundAway x + 7 := by
    intro x hx
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ x + 7 by linarith), if_pos hx, Int.floor_eq_iff]
    have h1 := Int.floor_le (x + 1 / 2)
    have h2 := Int.lt_floor_add_one (x + 1 / 2)
    push_cast
    constructor <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    show |2 - A047339 (n + 1)| = A047354 (n + 1)
    by_cases hn3 : n < 3
    · interval_cases n <;> simp [hAv1, hAv2, hAv3, hA1, hA2, hA3]
    · push_neg at hn3
      have hIH := IH (n - 3) (by omega)
      unfold P17479820878878291692.a at hIH
      simp only [SequenceMachineLib.memo_apply] at hIH
      have eIH : n - 3 + 1 = n - 2 := by omega
      rw [eIH] at hIH
      have hBn : A047339 (n + 1) = A047339 (n - 2) + 7 := by
        unfold A047339
        have e1 : n + 1 - 1 = n := by omega
        have e2 : n - 2 - 1 = n - 3 := by omega
        rw [e1, e2]
        exact hBstep3 n hn3
      have hAshift : A047354 (n + 1) = A047354 (n - 2) + 7 := by
        unfold A047354
        have e1 : n + 1 - 1 = n := by omega
        have e2 : n - 2 - 1 = n - 3 := by omega
        rw [e1, e2]
        have hshift := hCshift (n - 3)
        have e3 : n - 3 + 3 = n := by omega
        rw [e3] at hshift
        rw [hshift]
        exact hRoundAdd7 _ (hCnonneg _)
      have hXge : 2 ≤ A047339 (n - 2) := by
        unfold A047339
        have e2 : n - 2 - 1 = n - 3 := by omega
        rw [e2]
        exact hBge2 _
      rw [hBn, hAshift, ← hIH]
      rw [abs_of_nonpos (show 2 - (A047339 (n - 2) + 7) ≤ 0 by linarith), abs_of_nonpos (show 2 - A047339 (n - 2) ≤ 0 by linarith)]
      ring

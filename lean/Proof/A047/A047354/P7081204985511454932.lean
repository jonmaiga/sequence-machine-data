import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A008595(n)%A063089(n+1)` -/
theorem A047354.P7081204985511454932.correct : A047354.P7081204985511454932.Spec := by
  intro n
  have h0 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have h1 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0]
  have h2 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 2 = 12 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1]
  have h3 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 3 = 16 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2]
  have h4 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 4 = 22 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]
  have hrec : ∀ n, 5 ≤ n → SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] n = SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (n - 3) - SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] n (by simpa using hn) (by simpa using Nat.le_succ_of_le hn)
    simp [Finset.sum_range_succ] at h
    linarith [h]
  have h5 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 5 = 28 := by
    have hr := hrec 5 (by norm_num)
    norm_num [h4, h2, h1] at hr
    exact hr
  have h6 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] 6 = 32 := by
    have hr := hrec 6 (by norm_num)
    norm_num [h5, h3, h2] at hr
    exact hr
  have hQ : ∀ t, SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t) = (if t = 0 then 1 else 16 * (t : ℤ)) ∧ SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 1) = 16 * (t : ℤ) + 6 ∧ SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 2) = 16 * (t : ℤ) + 12 ∧ SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 3) = 16 * (t : ℤ) + 16 := by
    intro t
    induction t with
    | zero =>
      exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
    | succ t ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      by_cases ht : t = 0
      · subst ht
        exact ⟨by simpa using ih3, by simpa using h4, by simpa using h5, by simpa using h6⟩
      · have hB0 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t) = 16 * (t : ℤ) := by
          rw [ih0, if_neg ht]
        have hn1 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 4) = 16 * (((t + 1 : ℕ) : ℤ)) + 6 := by
          have hr := hrec (3 * t + 4) (by omega)
          rw [show 3 * t + 4 - 1 = 3 * t + 3 by omega, show 3 * t + 4 - 3 = 3 * t + 1 by omega, show 3 * t + 4 - 4 = 3 * t by omega, ih3, ih1, hB0] at hr
          rw [hr]
          push_cast
          ring
        have hn2 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 5) = 16 * (((t + 1 : ℕ) : ℤ)) + 12 := by
          have hr := hrec (3 * t + 5) (by omega)
          rw [show 3 * t + 5 - 1 = 3 * t + 4 by omega, show 3 * t + 5 - 3 = 3 * t + 2 by omega, show 3 * t + 5 - 4 = 3 * t + 1 by omega, hn1, ih2, ih1] at hr
          rw [hr]
          push_cast
          ring
        have hn3 : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 6) = 16 * (((t + 1 : ℕ) : ℤ)) + 16 := by
          have hr := hrec (3 * t + 6) (by omega)
          rw [show 3 * t + 6 - 1 = 3 * t + 5 by omega, show 3 * t + 6 - 3 = 3 * t + 3 by omega, show 3 * t + 6 - 4 = 3 * t + 2 by omega, hn2, ih3, ih2] at hr
          rw [hr]
          push_cast
          ring
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show 3 * (t + 1) = 3 * t + 3 by ring, if_neg (show ¬ (t + 1 = 0) by omega), ih3]
          push_cast
          ring
        · rw [show 3 * (t + 1) + 1 = 3 * t + 4 by ring]
          exact hn1
        · rw [show 3 * (t + 1) + 2 = 3 * t + 5 by ring]
          exact hn2
        · rw [show 3 * (t + 1) + 3 = 3 * t + 6 by ring]
          exact hn3
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcosper : ∀ (x : ℝ) (k : ℕ), Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.cos_add_two_pi, ih]
  have hsinper : ∀ (x : ℝ) (k : ℕ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [heq, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show (4 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  have hsin43 : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
    rw [show (4 * Real.pi / 3) = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    ring
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway (((m : ℤ)) : ℝ) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    have hm : (0 : ℝ) ≤ (((m : ℤ)) : ℝ) := by positivity
    rw [if_pos hm, Int.floor_eq_iff]
    refine ⟨by linarith, by linarith⟩
  have htmod : ∀ a b : ℕ, Int.tmod ((a : ℤ)) ((b : ℤ)) = (((a % b : ℕ)) : ℤ) := fun a b => rfl
  have hP0 : ∀ t, A047354.P2490861339891534541.a (3 * t) = ((((7 * t : ℕ)) : ℤ) : ℝ) := by
    intro t
    simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
    rw [show (2 : ℝ) * (((3 * t : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) by push_cast; ring, hcosper _ t, hsinper _ t, hcos23, hsin23]
    push_cast
    linear_combination (2 / 9 : ℝ) * hsqrt
  have hP1 : ∀ t, A047354.P2490861339891534541.a (3 * t + 1) = ((((7 * t + 1 : ℕ)) : ℤ) : ℝ) := by
    intro t
    simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
    rw [show (2 : ℝ) * (((3 * t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) by push_cast; ring, hcosper _ t, hsinper _ t, hcos43, hsin43]
    push_cast
    linear_combination (-(2 / 9 : ℝ)) * hsqrt
  have hP2 : ∀ t, A047354.P2490861339891534541.a (3 * t + 2) = ((((7 * t + 2 : ℕ)) : ℤ) : ℝ) := by
    intro t
    simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
    rw [show (2 : ℝ) * (((3 * t + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 0 + (((t + 1 : ℕ)) : ℝ) * (2 * Real.pi) by push_cast; ring, hcosper 0 (t + 1), hsinper 0 (t + 1), Real.cos_zero, Real.sin_zero]
    push_cast
    ring
  have hR0 : ∀ t, A047354 (3 * t + 1) = (((7 * t : ℕ)) : ℤ) := by
    intro t
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a (3 * t + 1 - 1)) = (((7 * t : ℕ)) : ℤ)
    rw [show 3 * t + 1 - 1 = 3 * t by omega, hP0 t]
    exact hround _
  have hR1 : ∀ t, A047354 (3 * t + 1 + 1) = (((7 * t + 1 : ℕ)) : ℤ) := by
    intro t
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a (3 * t + 1 + 1 - 1)) = (((7 * t + 1 : ℕ)) : ℤ)
    rw [show 3 * t + 1 + 1 - 1 = 3 * t + 1 by omega, hP1 t]
    exact hround _
  have hR2 : ∀ t, A047354 (3 * t + 2 + 1) = (((7 * t + 2 : ℕ)) : ℤ) := by
    intro t
    show SequenceMachineLib.roundAway (A047354.P2490861339891534541.a (3 * t + 2 + 1 - 1)) = (((7 * t + 2 : ℕ)) : ℤ)
    rw [show 3 * t + 2 + 1 - 1 = 3 * t + 2 by omega, hP2 t]
    exact hround _
  have hL0 : ∀ t, A047354.P7081204985511454932.a (3 * t) = (((7 * t : ℕ)) : ℤ) := by
    intro t
    have hB : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t) = (((if t = 0 then 1 else 16 * t : ℕ)) : ℤ) := by
      by_cases ht : t = 0
      · subst ht
        simpa using h0
      · have h := (hQ t).1
        rw [if_neg ht] at h ⊢
        exact_mod_cast h
    have hmod : (13 * (3 * t)) % (if t = 0 then 1 else 16 * t) = 7 * t := by
      by_cases ht : t = 0
      · subst ht
        simp
      · rw [if_neg ht, show 13 * (3 * t) = (7 * t) + (16 * t) * 2 by ring, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
    simp only [A047354.P7081204985511454932.a, A008595, A008595.P16021929412859907016.a, A063089, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hB, htmod, hmod]
  have hL1 : ∀ t, A047354.P7081204985511454932.a (3 * t + 1) = (((7 * t + 1 : ℕ)) : ℤ) := by
    intro t
    have hB : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 1) = (((16 * t + 6 : ℕ)) : ℤ) := by
      exact_mod_cast (hQ t).2.1
    have hmod : (13 * (3 * t + 1)) % (16 * t + 6) = 7 * t + 1 := by
      rw [show 13 * (3 * t + 1) = (7 * t + 1) + (16 * t + 6) * 2 by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [A047354.P7081204985511454932.a, A008595, A008595.P16021929412859907016.a, A063089, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hB, htmod, hmod]
  have hL2 : ∀ t, A047354.P7081204985511454932.a (3 * t + 2) = (((7 * t + 2 : ℕ)) : ℤ) := by
    intro t
    have hB : SequenceMachineLib.ogf [1, 5, 6, 3, 1] [1, -1, 0, -1, 1] (3 * t + 2) = (((16 * t + 12 : ℕ)) : ℤ) := by
      exact_mod_cast (hQ t).2.2.1
    have hmod : (13 * (3 * t + 2)) % (16 * t + 12) = 7 * t + 2 := by
      rw [show 13 * (3 * t + 2) = (7 * t + 2) + (16 * t + 12) * 2 by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [A047354.P7081204985511454932.a, A008595, A008595.P16021929412859907016.a, A063089, A063089.P2137032872820124832.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hB, htmod, hmod]
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ n = 3 * t + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · simp only [add_zero]
    rw [hL0 t, hR0 t]
  · rw [hL1 t, hR1 t]
  · rw [hL2 t, hR2 t]

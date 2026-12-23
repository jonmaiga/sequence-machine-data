import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((x+x^2+5x^3)/(1+x+x^2))]]` -/
theorem A047354.P4111805261032852837.correct : A047354.P4111805261032852837.Spec := by
  intro n
  have hg0 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hg1 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 1 = 1 := by
    have h := SequenceMachineLib.ogf_apply [0, 1, 1, 5] [1, 1, 1] 1
    rw [Finset.sum_range_one, hg0] at h
    have hn1 : ([0, 1, 1, 5] : List ℤ).getD 1 0 = 1 := rfl
    have hd1 : ([1, 1, 1] : List ℤ).getD (1 - 0) 0 = 1 := rfl
    rw [hn1, hd1] at h
    norm_num at h
    exact h
  have hg2 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 2 = 0 := by
    have h := SequenceMachineLib.ogf_apply [0, 1, 1, 5] [1, 1, 1] 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hg0, hg1] at h
    have hn2 : ([0, 1, 1, 5] : List ℤ).getD 2 0 = 1 := rfl
    have hd20 : ([1, 1, 1] : List ℤ).getD (2 - 0) 0 = 1 := rfl
    have hd21 : ([1, 1, 1] : List ℤ).getD (2 - 1) 0 = 1 := rfl
    rw [hn2, hd20, hd21] at h
    norm_num at h
    exact h
  have hg3 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 3 = 4 := by
    have h := SequenceMachineLib.ogf_apply [0, 1, 1, 5] [1, 1, 1] 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hg0, hg1, hg2] at h
    have hn3 : ([0, 1, 1, 5] : List ℤ).getD 3 0 = 5 := rfl
    have hd30 : ([1, 1, 1] : List ℤ).getD (3 - 0) 0 = 0 := rfl
    have hd31 : ([1, 1, 1] : List ℤ).getD (3 - 1) 0 = 1 := rfl
    have hd32 : ([1, 1, 1] : List ℤ).getD (3 - 2) 0 = 1 := rfl
    rw [hn3, hd30, hd31, hd32] at h
    norm_num at h
    exact h
  have hglag : ∀ n : ℕ, 4 ≤ n →
      SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] n =
        -SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] (n - 1) -
          SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] (n - 2) := by
    intro n hn
    have hlag := SequenceMachineLib.ogf_eq_lags ([0, 1, 1, 5] : List ℤ) ([1, 1, 1] : List ℤ) n
      (by show 4 ≤ n; exact hn) (by show 3 ≤ n + 1; omega)
    have hd1 : ([1, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
    have hd2 : ([1, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
    simp [Finset.sum_range_succ, hd1, hd2] at hlag
    linear_combination hlag
  have hg4 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 4 = -4 := by
    have h := hglag 4 (by norm_num)
    have e1 : (4 - 1 : ℕ) = 3 := rfl
    have e2 : (4 - 2 : ℕ) = 2 := rfl
    rw [e1, e2, hg3, hg2] at h
    norm_num at h
    exact h
  have hg5 : SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 5 = 0 := by
    have h := hglag 5 (by norm_num)
    have e1 : (5 - 1 : ℕ) = 4 := rfl
    have e2 : (5 - 2 : ℕ) = 3 := rfl
    rw [e1, e2, hg4, hg3] at h
    norm_num at h
    exact h
  have hf2lag : ∀ n : ℕ, 4 ≤ n →
      P4111805261032852837.f2 n = -P4111805261032852837.f2 (n - 1) - P4111805261032852837.f2 (n - 2) := by
    intro n hn
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] n =
      -SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] (n - 1) -
        SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] (n - 2)
    exact hglag n hn
  have hf2_0 : P4111805261032852837.f2 0 = 0 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 0 = 0
    exact hg0
  have hf2_1 : P4111805261032852837.f2 1 = 1 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 1 = 1
    exact hg1
  have hf2_2 : P4111805261032852837.f2 2 = 0 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 2 = 0
    exact hg2
  have hf2_3 : P4111805261032852837.f2 3 = 4 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 3 = 4
    exact hg3
  have hf2_4 : P4111805261032852837.f2 4 = -4 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 4 = -4
    exact hg4
  have hf2_5 : P4111805261032852837.f2 5 = 0 := by
    show SequenceMachineLib.ogf [0, 1, 1, 5] [1, 1, 1] 5 = 0
    exact hg5
  have hf1succ : ∀ n : ℕ, P4111805261032852837.f1 (n + 1) =
      P4111805261032852837.f1 n + P4111805261032852837.f2 (n + 1) := by
    intro n
    show (∑ j ∈ Finset.range ((n + 1) + 1), P4111805261032852837.f2 j) =
      (∑ j ∈ Finset.range (n + 1), P4111805261032852837.f2 j) + P4111805261032852837.f2 (n + 1)
    rw [Finset.sum_range_succ]
  have hasucc : ∀ n : ℕ, P4111805261032852837.a (n + 1) =
      P4111805261032852837.a n + P4111805261032852837.f1 (n + 1) := by
    intro n
    show (∑ j ∈ Finset.range ((n + 1) + 1), P4111805261032852837.f1 j) =
      (∑ j ∈ Finset.range (n + 1), P4111805261032852837.f1 j) + P4111805261032852837.f1 (n + 1)
    rw [Finset.sum_range_succ]
  have hf1_0 : P4111805261032852837.f1 0 = 0 := by
    show (∑ j ∈ Finset.range (0 + 1), P4111805261032852837.f2 j) = 0
    simp [hf2_0]
  have hf1_1 : P4111805261032852837.f1 1 = 1 := by
    simpa [hf1_0, hf2_1] using hf1succ 0
  have hf1_2 : P4111805261032852837.f1 2 = 1 := by
    simpa [hf1_1, hf2_2] using hf1succ 1
  have ha_0 : P4111805261032852837.a 0 = 0 := by
    show (∑ j ∈ Finset.range (0 + 1), P4111805261032852837.f1 j) = 0
    simp [hf1_0]
  have ha_1 : P4111805261032852837.a 1 = 1 := by
    simpa [ha_0, hf1_1] using hasucc 0
  have ha_2 : P4111805261032852837.a 2 = 2 := by
    simpa [ha_1, hf1_2] using hasucc 1
  have htriple : ∀ q : ℕ,
      (P4111805261032852837.f2 (3 * q) = if q = 0 then 0 else 4) ∧
      (P4111805261032852837.f2 (3 * q + 1) = if q = 0 then 1 else -4) ∧
      (P4111805261032852837.f2 (3 * q + 2) = 0) ∧
      (P4111805261032852837.f1 (3 * q) = if q = 0 then 0 else 5) ∧
      (P4111805261032852837.f1 (3 * q + 1) = 1) ∧
      (P4111805261032852837.f1 (3 * q + 2) = 1) ∧
      (P4111805261032852837.a (3 * q) = 7 * (q : ℤ)) ∧
      (P4111805261032852837.a (3 * q + 1) = 7 * (q : ℤ) + 1) ∧
      (P4111805261032852837.a (3 * q + 2) = 7 * (q : ℤ) + 2) := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hf2_0
      · simpa using hf2_1
      · simpa using hf2_2
      · simpa using hf1_0
      · simpa using hf1_1
      · simpa using hf1_2
      · simpa using ha_0
      · simpa using ha_1
      · simpa using ha_2
    | succ q ih =>
      obtain ⟨ihf20, ihf21, ihf22, ihf10, ihf11, ihf12, iha0, iha1, iha2⟩ := ih
      have e3 : 3 * (q + 1) = 3 * q + 3 := by ring
      have e31 : 3 * (q + 1) + 1 = 3 * q + 4 := by ring
      have e32 : 3 * (q + 1) + 2 = 3 * q + 5 := by ring
      rw [e32, e31, e3]
      rw [if_neg (by omega : ¬ (q + 1 = 0))]
      have hf2_next0 : P4111805261032852837.f2 (3 * q + 3) = 4 := by
        by_cases hq : q = 0
        · subst hq
          simpa using hf2_3
        · have hlag := hf2lag (3 * q + 3) (by omega)
          have e1 : 3 * q + 3 - 1 = 3 * q + 2 := by omega
          have e2 : 3 * q + 3 - 2 = 3 * q + 1 := by omega
          have ih21' : P4111805261032852837.f2 (3 * q + 1) = -4 := by
            simpa [hq] using ihf21
          rw [e1, e2, ihf22, ih21'] at hlag
          norm_num at hlag
          exact hlag
      have hf2_next1 : P4111805261032852837.f2 (3 * q + 4) = -4 := by
        by_cases hq : q = 0
        · subst hq
          simpa using hf2_4
        · have hlag := hf2lag (3 * q + 4) (by omega)
          have e1 : 3 * q + 4 - 1 = 3 * q + 3 := by omega
          have e2 : 3 * q + 4 - 2 = 3 * q + 2 := by omega
          rw [e1, e2, hf2_next0, ihf22] at hlag
          norm_num at hlag
          exact hlag
      have hf2_next2 : P4111805261032852837.f2 (3 * q + 5) = 0 := by
        by_cases hq : q = 0
        · subst hq
          simpa using hf2_5
        · have hlag := hf2lag (3 * q + 5) (by omega)
          have e1 : 3 * q + 5 - 1 = 3 * q + 4 := by omega
          have e2 : 3 * q + 5 - 2 = 3 * q + 3 := by omega
          rw [e1, e2, hf2_next1, hf2_next0] at hlag
          norm_num at hlag
          exact hlag
      have hf1_next0 : P4111805261032852837.f1 (3 * q + 3) = 5 := by
        have h := hf1succ (3 * q + 2)
        have e : 3 * q + 2 + 1 = 3 * q + 3 := by omega
        rw [e, ihf12, hf2_next0] at h
        norm_num at h
        exact h
      have hf1_next1 : P4111805261032852837.f1 (3 * q + 4) = 1 := by
        have h := hf1succ (3 * q + 3)
        have e : 3 * q + 3 + 1 = 3 * q + 4 := by omega
        rw [e, hf1_next0, hf2_next1] at h
        norm_num at h
        exact h
      have hf1_next2 : P4111805261032852837.f1 (3 * q + 5) = 1 := by
        have h := hf1succ (3 * q + 4)
        have e : 3 * q + 4 + 1 = 3 * q + 5 := by omega
        rw [e, hf1_next1, hf2_next2] at h
        norm_num at h
        exact h
      have ha_next0 : P4111805261032852837.a (3 * q + 3) = 7 * ((q + 1 : ℕ) : ℤ) := by
        have h := hasucc (3 * q + 2)
        have e : 3 * q + 2 + 1 = 3 * q + 3 := by omega
        rw [e, iha2, hf1_next0] at h
        rw [h]
        push_cast
        ring
      have ha_next1 : P4111805261032852837.a (3 * q + 4) = 7 * ((q + 1 : ℕ) : ℤ) + 1 := by
        have h := hasucc (3 * q + 3)
        have e : 3 * q + 3 + 1 = 3 * q + 4 := by omega
        rw [e, ha_next0, hf1_next1] at h
        rw [h]
      have ha_next2 : P4111805261032852837.a (3 * q + 5) = 7 * ((q + 1 : ℕ) : ℤ) + 2 := by
        have h := hasucc (3 * q + 4)
        have e : 3 * q + 4 + 1 = 3 * q + 5 := by omega
        rw [e, ha_next1, hf1_next2] at h
        rw [h]
        push_cast
        ring
      exact ⟨hf2_next0, hf2_next1, hf2_next2, hf1_next0, hf1_next1, hf1_next2, ha_next0, ha_next1, ha_next2⟩
  have hround : ∀ k : ℤ, 0 ≤ k → SequenceMachineLib.roundAway (k : ℝ) = k := by
    intro k hk
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  have hcosper : ∀ (k : ℕ) (x : ℝ), Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      have e : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsinper : ∀ (k : ℕ) (x : ℝ), Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      have e : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add_two_pi, ih]
  have htrig : ∀ q r : ℕ,
      Real.cos (2 * (((3 * q + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.cos (2 * (((r : ℕ) : ℝ) + 1) * Real.pi / 3) ∧
      Real.sin (2 * (((3 * q + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sin (2 * (((r : ℕ) : ℝ) + 1) * Real.pi / 3) := by
    intro q r
    have e : (2 * (((3 * q + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
        (2 * (((r : ℕ) : ℝ) + 1) * Real.pi / 3) + (q : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    constructor
    · rw [e, hcosper]
    · rw [e, hsinper]
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hdecomp : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), by omega⟩
  obtain ⟨q, r, hr, hn⟩ := hdecomp
  have ht := htriple q
  obtain ⟨ihf20, ihf21, ihf22, ihf10, ihf11, ihf12, iha0, iha1, iha2⟩ := ht
  interval_cases r
  · have ha_n : P4111805261032852837.a n = 7 * (q : ℤ) := by
      rw [hn]
      simpa using iha0
    have hPa : A047354.P2490861339891534541.a n = ((7 * (q : ℤ) : ℤ) : ℝ) := by
      have hc0 := (htrig q 0).1
      have hs0 := (htrig q 0).2
      have hcval : Real.cos (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        have e : (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.pi - Real.pi / 3 := by
          push_cast
          ring
        rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
        norm_num
      have hsval : Real.sin (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
        have e : (2 * (((0 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.pi - Real.pi / 3 := by
          push_cast
          ring
        rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hterm : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
        linear_combination 2 * hsqrt
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      rw [hn, hc0, hs0, hcval, hsval, hterm]
      push_cast
      ring
    have hA : A047354 (n + 1) = 7 * (q : ℤ) := by
      simp only [A047354, Nat.add_sub_cancel]
      rw [hPa]
      exact hround _ (by positivity)
    rw [ha_n, hA]
  · have ha_n : P4111805261032852837.a n = 7 * (q : ℤ) + 1 := by
      rw [hn]
      simpa using iha1
    have hPa : A047354.P2490861339891534541.a n = (((7 * (q : ℤ) + 1 : ℤ)) : ℝ) := by
      have hc1 := (htrig q 1).1
      have hs1 := (htrig q 1).2
      have hcval : Real.cos (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
        have e : (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.pi / 3 + Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
        norm_num
      have hsval : Real.sin (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        have e : (2 * (((1 : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.pi / 3 + Real.pi := by
          push_cast
          ring
        rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
      have hterm : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
        linear_combination (-2) * hsqrt
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      rw [hn, hc1, hs1, hcval, hsval, hterm]
      push_cast
      ring
    have hA : A047354 (n + 1) = 7 * (q : ℤ) + 1 := by
      simp only [A047354, Nat.add_sub_cancel]
      rw [hPa]
      exact hround _ (by positivity)
    rw [ha_n, hA]
  · have ha_n : P4111805261032852837.a n = 7 * (q : ℤ) + 2 := by
      rw [hn]
      simpa using iha2
    have hPa : A047354.P2490861339891534541.a n = (((7 * (q : ℤ) + 2 : ℤ)) : ℝ) := by
      have hc2 := (htrig q 2).1
      have hs2 := (htrig q 2).2
      have hcval : Real.cos (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
        have e : (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.cos_two_pi]
      have hsval : Real.sin (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
        have e : (2 * (((2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 2 * Real.pi := by
          push_cast
          ring
        rw [e, Real.sin_two_pi]
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      rw [hn, hc2, hs2, hcval, hsval]
      push_cast
      ring
    have hA : A047354 (n + 1) = 7 * (q : ℤ) + 2 := by
      simp only [A047354, Nat.add_sub_cancel]
      rw [hPa]
      exact hround _ (by positivity)
    rw [ha_n, hA]

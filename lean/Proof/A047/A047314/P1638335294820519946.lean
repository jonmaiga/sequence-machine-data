import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(∑[gcd(5, 2-n)]+n-1)/2` -/
theorem A047314.P1638335294820519946.correct : A047314.P1638335294820519946.Spec := by
  have hf_char : ∀ j : ℕ, P1638335294820519946.f1 j =
      if (5 : ℤ) ∣ (2 - (j : ℤ)) then 5 else 1 := by
    intro j
    have hg : P1638335294820519946.f1 j =
        Nat.gcd 5 (Int.natAbs (2 - (j : ℤ))) := by
      simp [P1638335294820519946.f1, Int.gcd]
    have hNat_of_int : (5 : ℤ) ∣ (2 - (j : ℤ)) →
        5 ∣ Int.natAbs (2 - (j : ℤ)) := by
      intro hx
      have h2 := Int.natAbs_dvd_natAbs.mpr hx
      simpa using h2
    have hInt_of_nat : 5 ∣ Int.natAbs (2 - (j : ℤ)) →
        (5 : ℤ) ∣ (2 - (j : ℤ)) := by
      intro hx
      have h2 : Int.natAbs (5 : ℤ) ∣ Int.natAbs (2 - (j : ℤ)) := by
        simpa using hx
      exact Int.natAbs_dvd_natAbs.mp h2
    have hcases : Nat.gcd 5 (Int.natAbs (2 - (j : ℤ))) = 1 ∨
        Nat.gcd 5 (Int.natAbs (2 - (j : ℤ))) = 5 := by
      set g := Nat.gcd 5 (Int.natAbs (2 - (j : ℤ))) with hgdef
      have hdvd : g ∣ 5 := Nat.gcd_dvd_left _ _
      have hle : g ≤ 5 := Nat.le_of_dvd (by norm_num) hdvd
      have hne : g ≠ 0 := by
        intro h0
        rw [h0] at hdvd
        obtain ⟨k, hk⟩ := hdvd
        norm_num at hk
      have hpos : 0 < g := by omega
      interval_cases g
      · exact Or.inl rfl
      · norm_num at hdvd
      · norm_num at hdvd
      · norm_num at hdvd
      · exact Or.inr rfl
    by_cases hdir : (5 : ℤ) ∣ (2 - (j : ℤ))
    · rw [if_pos hdir, hg]
      rcases hcases with hc | hc
      · have h5 := Nat.gcd_eq_left (hNat_of_int hdir)
        rw [hc] at h5
        norm_num at h5
      · exact hc
    · rw [if_neg hdir, hg]
      rcases hcases with hc | hc
      · exact hc
      · exfalso
        apply hdir
        apply hInt_of_nat
        have hd := Nat.gcd_dvd_right 5 (Int.natAbs (2 - (j : ℤ)))
        rw [hc] at hd
        exact hd
  have hf_period : ∀ k : ℕ, P1638335294820519946.f1 (k + 5) =
      P1638335294820519946.f1 k := by
    intro k
    rw [hf_char (k + 5), hf_char k]
    have e1 : (2 - (k : ℤ)) = (2 - (((k + 5 : ℕ) : ℤ))) + 5 := by
      push_cast
      ring
    have e2 : (2 - (((k + 5 : ℕ) : ℤ))) = (2 - (k : ℤ)) - 5 := by
      push_cast
      ring
    have heq : ((5 : ℤ) ∣ (2 - (((k + 5 : ℕ) : ℤ)))) ↔
        ((5 : ℤ) ∣ (2 - (k : ℤ))) := by
      constructor
      · intro h
        rw [e1]
        exact dvd_add h (dvd_refl _)
      · intro h
        rw [e2]
        exact dvd_sub h (dvd_refl _)
    by_cases h : (5 : ℤ) ∣ (2 - (((k + 5 : ℕ) : ℤ)))
    · rw [if_pos h, if_pos (heq.mp h)]
    · rw [if_neg h, if_neg (fun hk => h (heq.mpr hk))]
  have hf0 : P1638335294820519946.f1 0 = 1 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have hf1 : P1638335294820519946.f1 1 = 1 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have hf2 : P1638335294820519946.f1 2 = 5 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have hf3 : P1638335294820519946.f1 3 = 1 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have hf4 : P1638335294820519946.f1 4 = 1 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have hf5 : P1638335294820519946.f1 5 = 1 := by
    simp only [P1638335294820519946.f1, SequenceMachineLib.memo_apply]
    decide
  have ha0 : P1638335294820519946.a 0 = 0 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha1 : P1638335294820519946.a 1 = 1 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha2 : P1638335294820519946.a 2 = 4 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha3 : P1638335294820519946.a 3 = 5 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha4 : P1638335294820519946.a 4 = 6 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha5 : P1638335294820519946.a 5 = 7 := by
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  have ha_rec : ∀ m : ℕ, P1638335294820519946.a (m + 6) =
      P1638335294820519946.a (m + 5) + P1638335294820519946.a (m + 1) -
        P1638335294820519946.a m := by
    intro m
    have hS1 : (∑ j ∈ Finset.range ((m + 5) + 1), P1638335294820519946.f1 j) +
        P1638335294820519946.f1 (m + 6) =
        ∑ j ∈ Finset.range ((m + 6) + 1), P1638335294820519946.f1 j := by
      have e : (m + 5) + 1 = m + 6 := by omega
      rw [e]
      exact (Finset.sum_range_succ _ _).symm
    have hS2 : (∑ j ∈ Finset.range (m + 1), P1638335294820519946.f1 j) +
        P1638335294820519946.f1 (m + 1) =
        ∑ j ∈ Finset.range ((m + 1) + 1), P1638335294820519946.f1 j := by
      exact (Finset.sum_range_succ _ _).symm
    have hfper : P1638335294820519946.f1 (m + 6) =
        P1638335294820519946.f1 (m + 1) := by
      have h := hf_period (m + 1)
      have e : (m + 1) + 5 = m + 6 := by omega
      rw [e] at h
      exact h
    simp only [P1638335294820519946.a, SequenceMachineLib.memo_apply]
    rw [← hS1, ← hS2, hfper]
    push_cast
    ring
  have hb0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    simp
  have hb1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      mul_zero, zero_mul, hb0]
    decide
  have hb2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      mul_zero, zero_mul, hb0, hb1]
    decide
  have hb3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      mul_zero, zero_mul, hb0, hb1, hb2]
    decide
  have hb4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      mul_zero, zero_mul, hb0, hb1, hb2, hb3]
    decide
  have hb5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
      mul_zero, zero_mul, hb0, hb1, hb2, hb3, hb4]
    decide
  have hbrec_ogf : ∀ m : ℕ,
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 6) =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 5) +
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m + 1) -
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m := by
    intro m
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] (m + 6)
      (by show 6 ≤ m + 6; omega)
      (by show 7 ≤ m + 6 + 1; omega)
    have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := by decide
    simp only [hlen, Finset.sum_range_succ, Finset.sum_range_zero] at h
    have e1 : m + 6 - (0 + 1) = m + 5 := by omega
    have e2 : m + 6 - (1 + 1) = m + 4 := by omega
    have e3 : m + 6 - (2 + 1) = m + 3 := by omega
    have e4 : m + 6 - (3 + 1) = m + 2 := by omega
    have e5 : m + 6 - (4 + 1) = m + 1 := by omega
    have e6 : m + 6 - (5 + 1) = m := by omega
    have gd0 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (0 + 1) 0 = -1 := by decide
    have gd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (1 + 1) 0 = 0 := by decide
    have gd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (2 + 1) 0 = 0 := by decide
    have gd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (3 + 1) 0 = 0 := by decide
    have gd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (4 + 1) 0 = -1 := by decide
    have gd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD (5 + 1) 0 = 1 := by decide
    simp only [e1, e2, e3, e4, e5, e6, gd0, gd1, gd2, gd3, gd4, gd5] at h
    simp only [zero_mul, mul_zero, one_mul, add_zero, zero_add] at h
    linarith [h]
  have hbrec_b : ∀ m : ℕ, P876396491960630630.a (m + 6) =
      P876396491960630630.a (m + 5) + P876396491960630630.a (m + 1) -
        P876396491960630630.a m := by
    intro m
    have h := hbrec_ogf m
    simp only [P876396491960630630.a, SequenceMachineLib.memo_apply]
    exact h
  have key : ∀ n : ℕ, P1638335294820519946.a n =
      (P876396491960630630.a n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;>
          simp only [P876396491960630630.a, SequenceMachineLib.memo_apply,
            ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5] <;>
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        have ih5 := ih (m + 5) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        rw [ha_rec m, hbrec_b m]
        push_cast
        rw [ih5, ih1, ih0]
  intro n
  have h := key n
  simp only [A047314, Nat.add_sub_cancel]
  exact h

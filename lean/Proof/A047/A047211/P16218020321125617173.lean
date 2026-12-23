import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[val(∏{p}[n, #], 2)+2]` -/
theorem A047211.P16218020321125617173.correct : A047211.P16218020321125617173.Spec := by
  intro n
  have hval_eq : ∀ l p : ℕ, 0 < l → p.Prime → SequenceMachineLib.valuation l p = Nat.factorization l p := by
    intro l
    refine Nat.strong_induction_on l ?_
    intro l ih p hl hp
    by_cases hdvd : p ∣ l
    · have hcond : 2 ≤ p ∧ 0 < l ∧ p ∣ l := ⟨hp.two_le, hl, hdvd⟩
      have hlt : l / p < l := Nat.div_lt_self hl hp.one_lt
      have hpos : 0 < l / p := Nat.div_pos (Nat.le_of_dvd hl hdvd) hp.pos
      have hpp : Nat.factorization p p = 1 := by
        rw [hp.factorization]
        simp
      have hfact : Nat.factorization l p = Nat.factorization (l / p) p + 1 := by
        have h1 : Nat.factorization (p * (l / p)) p = Nat.factorization (l / p) p + 1 := by
          rw [Nat.factorization_mul hp.pos.ne' hpos.ne']
          simp only [Finsupp.add_apply, hpp]
          omega
        rwa [Nat.mul_div_cancel' hdvd] at h1
      unfold SequenceMachineLib.valuation
      rw [dif_pos hcond, ih (l / p) hlt p hpos hp, hfact]
    · have hcond : ¬ (2 ≤ p ∧ 0 < l ∧ p ∣ l) := fun h => hdvd h.2.2
      unfold SequenceMachineLib.valuation
      rw [dif_neg hcond, Nat.factorization_eq_zero_of_not_dvd hdvd]
  have h2prime : Nat.Prime 2 := by norm_num
  have hf1 : ∀ j : ℕ, P16218020321125617173.f1 j = (if j ≠ 0 ∧ 2 ∣ j then 1 else 0) + 2 := by
    intro j
    have hprod_pos : 0 < ∏ p ∈ Nat.primeFactors j, p := by
      apply Finset.prod_pos
      intro p hp_mem
      exact (Nat.mem_primeFactors.mp hp_mem).1.pos
    have hfact_sum : Nat.factorization (∏ p ∈ Nat.primeFactors j, p) 2 =
        ∑ p ∈ Nat.primeFactors j, Nat.factorization p 2 := by
      have hne : ∀ p ∈ Nat.primeFactors j, p ≠ 0 :=
        fun p hp_mem => (Nat.mem_primeFactors.mp hp_mem).1.pos.ne'
      rw [Nat.factorization_prod hne]
      simp
    have hsum : (∑ p ∈ Nat.primeFactors j, Nat.factorization p 2) =
        if j ≠ 0 ∧ 2 ∣ j then 1 else 0 := by
      by_cases hj : j ≠ 0 ∧ 2 ∣ j
      · rw [if_pos hj]
        refine Eq.trans (Finset.sum_eq_single 2 ?_ ?_) ?_
        · intro p hp_mem hp_ne
          have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h2p
          rcases (Nat.dvd_prime hp_prime).mp h2p with h | h
          · norm_num at h
          · exact hp_ne h.symm
        · intro h2_not_mem
          exfalso
          exact h2_not_mem (Nat.mem_primeFactors.mpr ⟨h2prime, hj.2, hj.1⟩)
        · rw [h2prime.factorization]
          simp
      · rw [if_neg hj]
        apply Finset.sum_eq_zero
        intro p hp_mem
        have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h2p
        rcases (Nat.dvd_prime hp_prime).mp h2p with h | h
        · norm_num at h
        · have hp_eq2 : p = 2 := h.symm
          have hmem := Nat.mem_primeFactors.mp hp_mem
          rw [hp_eq2] at hmem
          exact hj ⟨hmem.2.2, hmem.2.1⟩
    have hf1_eq : P16218020321125617173.f1 j =
        SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors j, p) 2 + 2 := by
      simp only [P16218020321125617173.f1, P16218020321125617173.f2, SequenceMachineLib.memo_apply]
    rw [hf1_eq, hval_eq _ 2 hprod_pos h2prime, hfact_sum, hsum]
  have ha : ∀ m : ℕ, P16218020321125617173.a m = m / 2 + 2 * (m + 1) := by
    intro m
    induction m with
    | zero =>
        simp only [P16218020321125617173.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero]
        rw [hf1 0]
        simp
    | succ m ih =>
        have hstep : P16218020321125617173.a (m + 1) = P16218020321125617173.a m + P16218020321125617173.f1 (m + 1) := by
          simp only [P16218020321125617173.a, SequenceMachineLib.memo_apply]
          rw [Finset.sum_range_succ]
        have hsucc : P16218020321125617173.a (m + 1) = (m + 1) / 2 + 2 * (m + 1 + 1) := by
          rw [hstep, ih, hf1 (m + 1)]
          by_cases h2 : 2 ∣ m + 1
          · rw [if_pos ⟨by omega, h2⟩]
            have hexp : (m + 1) / 2 = m / 2 + 1 := by omega
            rw [hexp]
            omega
          · rw [if_neg (fun h => h2 h.2)]
            have hexp : (m + 1) / 2 = m / 2 := by omega
            rw [hexp]
            omega
        exact hsucc
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have h1 : 2 * (k / 2) ≤ k := by omega
    have h2 : k < 2 * (k / 2 + 1) := by omega
    have h1' : ((k / 2 : ℕ) : ℚ) ≤ (k : ℚ) / 2 := by
      have h1'' : (2 : ℚ) * ((k / 2 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
      linarith
    have h2' : (k : ℚ) / 2 < ((k / 2 : ℕ) : ℚ) + 1 := by
      have h2'' : (k : ℚ) < (2 : ℚ) * (((k / 2 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
      linarith
    constructor
    · push_cast
      exact h1'
    · push_cast
      exact h2'
  have hRHS : A047211 (n + 1) = (((5 * n + 4) / 2 : ℕ) : ℤ) := by
    have hnm1 : (n + 1) - 1 = n := by omega
    simp only [A047211, A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply, hnm1]
    rw [← hfloor (5 * n + 4)]
    congr 1
    push_cast
    ring
  have ha_eq : (P16218020321125617173.a n : ℤ) = (((5 * n + 4) / 2 : ℕ) : ℤ) := by
    rw [ha n]
    congr 1
    omega
  rw [ha_eq, hRHS]

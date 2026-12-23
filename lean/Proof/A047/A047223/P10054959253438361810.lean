import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∏{p}[n, C(3, C(3, #))]]` -/
theorem A047223.P10054959253438361810.correct : A047223.P10054959253438361810.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P10054959253438361810.f2 j = j := by
    intro j
    simp [P10054959253438361810.f2]
  have hg : ∀ p : ℕ, p.Prime → Nat.choose 3 (Nat.choose 3 p)
      = if p = 3 then 3 else 1 := by
    intro p hp
    by_cases h3 : p = 3
    · subst h3
      decide
    · have hif : (if p = 3 then (3 : ℕ) else 1) = 1 := by simp [h3]
      rw [hif]
      by_cases h2 : p = 2
      · subst h2
        decide
      · have hpgt : 3 < p := by
          have h2le := hp.two_le
          omega
        have hc : Nat.choose 3 p = 0 := Nat.choose_eq_zero_of_lt hpgt
        rw [hc]
        decide
  have hf1unfold : ∀ j : ℕ, P10054959253438361810.f1 j
      = ∏ p ∈ Nat.primeFactors j, Nat.choose 3 (Nat.choose 3 p) := by
    intro j
    simp [P10054959253438361810.f1, hf2]
  have hf1 : ∀ j : ℕ, P10054959253438361810.f1 j
      = if (j ≠ 0 ∧ 3 ∣ j) then 3 else 1 := by
    intro j
    rw [hf1unfold j]
    by_cases hj : j ≠ 0 ∧ 3 ∣ j
    · rw [if_pos hj]
      have h3mem : 3 ∈ Nat.primeFactors j := by
        rw [Nat.mem_primeFactors]
        exact ⟨by norm_num, hj.2, hj.1⟩
      have herase : ∏ p ∈ (Nat.primeFactors j).erase 3,
          Nat.choose 3 (Nat.choose 3 p) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hp' := Finset.mem_erase.mp hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
        have hifp : (if p = 3 then (3 : ℕ) else 1) = 1 := by simp [hp'.1]
        rw [hg p hpp, hifp]
      have hmul := Finset.mul_prod_erase (Nat.primeFactors j)
        (fun p : ℕ => Nat.choose 3 (Nat.choose 3 p)) h3mem
      rw [← hmul, herase, mul_one]
      decide
    · rw [if_neg hj]
      apply Finset.prod_eq_one
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpne : p ≠ 3 := by
        intro h
        apply hj
        have hm := Nat.mem_primeFactors.mp hp
        subst h
        exact ⟨hm.2.2, hm.2.1⟩
      have hifp : (if p = 3 then (3 : ℕ) else 1) = 1 := by simp [hpne]
      rw [hg p hpp, hifp]
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P10054959253438361810.f1 j)
      = (m + 1) + 2 * (m / 3) := by
    intro m
    induction m with
    | zero =>
      have h0 : P10054959253438361810.f1 0 = 1 := by
        rw [hf1 0]
        simp
      simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hdvd : 3 ∣ (k + 1)
      · have hcond : (k + 1) ≠ 0 ∧ 3 ∣ (k + 1) := ⟨by omega, hdvd⟩
        have hf : P10054959253438361810.f1 (k + 1) = 3 := by
          rw [hf1 (k + 1), if_pos hcond]
        rw [hf]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by
          obtain ⟨t, ht⟩ := hdvd
          omega
        rw [hdiv]
        ring
      · have hcond : ¬ ((k + 1) ≠ 0 ∧ 3 ∣ (k + 1)) := fun h => hdvd h.2
        have hf : P10054959253438361810.f1 (k + 1) = 1 := by
          rw [hf1 (k + 1), if_neg hcond]
        rw [hf]
        have hdiv : (k + 1) / 3 = k / 3 := by
          have hmod : (k + 1) % 3 ≠ 0 := by
            intro hm
            exact hdvd (Nat.dvd_of_mod_eq_zero hm)
          have hk_eq : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
          have hlt3 : k % 3 < 3 := Nat.mod_lt k (by norm_num)
          omega
        rw [hdiv]
        ring
  have ha : P10054959253438361810.a n = (n + 1) + 2 * (n / 3) := by
    have hdef : P10054959253438361810.a n
        = ∑ j ∈ Finset.range (n + 1), P10054959253438361810.f1 j := by
      simp [P10054959253438361810.a]
    rw [hdef]
    exact hsum n
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have hle : n / 3 * 3 ≤ n := Nat.div_mul_le_self n 3
      have hleQ : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast hle
      linarith
    · have hlt : n < 3 * (n / 3 + 1) := by omega
      have hltQ : (n : ℚ) < 3 * (((n / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast hlt
      linarith
  have hRHS : A047223 (n + 1)
      = 2 * ⌊(n : ℚ) / 3⌋ + ((n : ℤ) + 1) := by
    have hsub : n + 1 - 1 = n := by omega
    simp [A047223, A047223.P7534616584620956338.a, hsub]
  rw [ha, hRHS, hfloor]
  push_cast
  ring

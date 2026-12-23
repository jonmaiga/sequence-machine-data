import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∏{p}[n, ceil(3/#)²]]` -/
theorem A047216.P12773336805245977131.correct : A047216.P12773336805245977131.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P12773336805245977131.f2 j = j := by
    intro j
    simp [P12773336805245977131.f2]
  have hg : ∀ p : ℕ, p.Prime → ⌈3 / (p : ℚ)⌉ ^ 2
      = if p = 2 then (4 : ℤ) else 1 := by
    intro p hp
    by_cases h2 : p = 2
    · subst h2
      rw [if_pos rfl]
      have hc : ⌈3 / ((2 : ℕ) : ℚ)⌉ = 2 := by
        rw [Int.ceil_eq_iff]
        norm_num
      rw [hc]
      norm_num
    · rw [if_neg h2]
      have hp3 : 3 ≤ p := by
        have hle := hp.two_le
        omega
      have hpposQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have hlt : (0 : ℚ) < 3 / (p : ℚ) := div_pos (by norm_num) hpposQ
      have hle : 3 / (p : ℚ) ≤ 1 :=
        (div_le_one hpposQ).mpr (by exact_mod_cast hp3)
      have hc : ⌈3 / (p : ℚ)⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        exact ⟨by simpa using hlt, by simpa using hle⟩
      rw [hc]
      norm_num
  have hf1unfold : ∀ j : ℕ, P12773336805245977131.f1 j
      = ∏ p ∈ Nat.primeFactors j, ⌈3 / (p : ℚ)⌉ ^ 2 := by
    intro j
    simp [P12773336805245977131.f1, hf2]
  have hf1 : ∀ j : ℕ, P12773336805245977131.f1 j
      = if (j ≠ 0 ∧ 2 ∣ j) then (4 : ℤ) else 1 := by
    intro j
    rw [hf1unfold j]
    by_cases hj : j ≠ 0 ∧ 2 ∣ j
    · rw [if_pos hj]
      have h2mem : 2 ∈ Nat.primeFactors j := by
        rw [Nat.mem_primeFactors]
        exact ⟨by norm_num, hj.2, hj.1⟩
      have herase : ∏ p ∈ (Nat.primeFactors j).erase 2,
          ⌈3 / (p : ℚ)⌉ ^ 2 = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have hp' := Finset.mem_erase.mp hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
        have hifp : (if p = 2 then (4 : ℤ) else 1) = 1 := by simp [hp'.1]
        rw [hg p hpp, hifp]
      have hmul := Finset.mul_prod_erase (Nat.primeFactors j)
        (fun p : ℕ => ⌈3 / (p : ℚ)⌉ ^ 2) h2mem
      rw [← hmul, herase, mul_one]
      simpa using hg 2 (by norm_num)
    · rw [if_neg hj]
      apply Finset.prod_eq_one
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpne : p ≠ 2 := by
        intro h
        apply hj
        have hm := Nat.mem_primeFactors.mp hp
        subst h
        exact ⟨hm.2.2, hm.2.1⟩
      have hifp : (if p = 2 then (4 : ℤ) else 1) = 1 := by simp [hpne]
      rw [hg p hpp, hifp]
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P12773336805245977131.f1 j)
      = ((m : ℤ) + 1) + 3 * ((m / 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 : P12773336805245977131.f1 0 = 1 := by
        rw [hf1 0]
        simp
      simp [h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hdvd : 2 ∣ (k + 1)
      · have hcond : (k + 1) ≠ 0 ∧ 2 ∣ (k + 1) := ⟨by omega, hdvd⟩
        have hf : P12773336805245977131.f1 (k + 1) = 4 := by
          rw [hf1 (k + 1), if_pos hcond]
        rw [hf]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by
          obtain ⟨t, ht⟩ := hdvd
          omega
        rw [hdiv]
        push_cast
        ring
      · have hcond : ¬ ((k + 1) ≠ 0 ∧ 2 ∣ (k + 1)) := fun h => hdvd h.2
        have hf : P12773336805245977131.f1 (k + 1) = 1 := by
          rw [hf1 (k + 1), if_neg hcond]
        rw [hf]
        have hdiv : (k + 1) / 2 = k / 2 := by
          have hmod : (k + 1) % 2 ≠ 0 := by
            intro hm
            exact hdvd (Nat.dvd_of_mod_eq_zero hm)
          have hk_eq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
          have hlt2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
          omega
        rw [hdiv]
        push_cast
        ring
  have ha : P12773336805245977131.a n
      = ((n : ℤ) + 1) + 3 * ((n / 2 : ℕ) : ℤ) := by
    have hdef : P12773336805245977131.a n
        = ∑ j ∈ Finset.range (n + 1), P12773336805245977131.f1 j := by
      simp [P12773336805245977131.a]
    rw [hdef]
    exact hsum n
  have hb0 : A047216.P8081485729369326129.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7)
      (show 0 < [(1 : ℤ)].length by simp)
    simp only [A047216.P8081485729369326129.a]
    rw [h]
    simp
  have hbrec : ∀ n : ℕ, 1 ≤ n →
      A047216.P8081485729369326129.a n
        = 5 * ((n : ℤ) + 1) - A047216.P8081485729369326129.a (n - 1) - 7 := by
    intro n hn
    have hlen : [(1 : ℤ)].length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) hlen
    have hlt : n - 1 < n := by omega
    simp only [A047216.P8081485729369326129.a]
    rw [h]
    simp [hlt]
  have hb : ∀ k : ℕ, A047216.P8081485729369326129.a k
      = ((k : ℤ) + 1) + 3 * ((k / 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [hb0]
    | succ k ih =>
      have hrec := hbrec (k + 1) (by omega)
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hrec
      rw [hrec, ih]
      by_cases hdvd : 2 ∣ k
      · have hdiv : (k + 1) / 2 = k / 2 := by
          obtain ⟨t, ht⟩ := hdvd
          omega
        have hkrel : k = 2 * (k / 2) := by
          obtain ⟨t, ht⟩ := hdvd
          omega
        have hkrelZ : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) := by
          exact_mod_cast hkrel
        rw [hdiv]
        push_cast
        linarith
      · have hmod : k % 2 = 1 := by
          have hlt2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
          have hne : k % 2 ≠ 0 :=
            fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm)
          omega
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hkrel : k = 2 * (k / 2) + 1 := by omega
        have hkrelZ : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 := by
          exact_mod_cast hkrel
        rw [hdiv]
        push_cast
        linarith
  have hRHS : A047216 (n + 1)
      = ((n : ℤ) + 1) + 3 * ((n / 2 : ℕ) : ℤ) := by
    have hsub : n + 1 - 1 = n := by omega
    simp only [A047216, hsub]
    exact hb n
  rw [ha, hRHS]

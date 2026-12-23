import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[val(∏{p}[n, #], 2)+3]` -/
theorem A047280.P12657247584871988196.correct : A047280.P12657247584871988196.Spec := by
  intro n
  have hf2 : ∀ k, P12657247584871988196.f2 k = k := by
    intro k
    simp [P12657247584871988196.f2]
  have prod_odd : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a s ha ih hs
      rw [Finset.prod_insert ha]
      exact Odd.mul (hs a (Finset.mem_insert_self a s))
        (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)))
  have hval_zero : ∀ m : ℕ, ¬ 2 ∣ m → SequenceMachineLib.valuation m 2 = 0 := by
    intro m hm
    have hcond : ¬ (2 ≤ 2 ∧ 0 < m ∧ 2 ∣ m) := fun h => hm h.2.2
    rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
  have hval_one : ∀ m : ℕ, 0 < m → 2 ∣ m → ¬ 2 ∣ m / 2 →
      SequenceMachineLib.valuation m 2 = 1 := by
    intro m hpos hdvd hhalf
    have hcond : 2 ≤ 2 ∧ 0 < m ∧ 2 ∣ m := ⟨le_refl 2, hpos, hdvd⟩
    rw [SequenceMachineLib.valuation.eq_1, dif_pos hcond, hval_zero _ hhalf]
  have hvalprod : ∀ k : ℕ, SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors k, p) 2 =
      if 2 ∣ k ∧ k ≠ 0 then 1 else 0 := by
    intro k
    by_cases h : 2 ∣ k ∧ k ≠ 0
    · rw [if_pos h]
      have hmem : 2 ∈ Nat.primeFactors k := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_two, h.1, h.2⟩
      have hodd_erase : Odd (∏ p ∈ (Nat.primeFactors k).erase 2, p) := by
        apply prod_odd
        intro p hp
        have hp' := Finset.mem_erase.mp hp
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp'.2).1
        exact hpprime.odd_of_ne_two hp'.1
      have hsplit : (∏ p ∈ Nat.primeFactors k, p) =
          2 * ∏ p ∈ (Nat.primeFactors k).erase 2, p := by
        have hm := Finset.mul_prod_erase (Nat.primeFactors k) (fun p => p) hmem
        simpa using hm.symm
      have hnotdvd : ¬ 2 ∣ (∏ p ∈ Nat.primeFactors k, p) / 2 := by
        intro hd
        rw [hsplit] at hd
        have heq : (2 * ∏ p ∈ (Nat.primeFactors k).erase 2, p) / 2 =
            ∏ p ∈ (Nat.primeFactors k).erase 2, p := by omega
        rw [heq] at hd
        obtain ⟨t, ht⟩ := hd
        obtain ⟨u, hu⟩ := hodd_erase
        omega
      have hpos : 0 < ∏ p ∈ Nat.primeFactors k, p := by
        rw [hsplit]
        obtain ⟨u, hu⟩ := hodd_erase
        omega
      have hdvd : 2 ∣ ∏ p ∈ Nat.primeFactors k, p := by
        rw [hsplit]
        exact ⟨∏ p ∈ (Nat.primeFactors k).erase 2, p, rfl⟩
      exact hval_one _ hpos hdvd hnotdvd
    · rw [if_neg h]
      have hnotmem : 2 ∉ Nat.primeFactors k := by
        intro hm
        apply h
        exact ⟨(Nat.mem_primeFactors.mp hm).2.1, (Nat.mem_primeFactors.mp hm).2.2⟩
      have hodd_prod : Odd (∏ p ∈ Nat.primeFactors k, p) := by
        apply prod_odd
        intro p hp
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpne : p ≠ 2 := by
          rintro rfl
          exact hnotmem hp
        exact hpprime.odd_of_ne_two hpne
      have hnotdvd : ¬ 2 ∣ ∏ p ∈ Nat.primeFactors k, p := by
        intro hd
        obtain ⟨t, ht⟩ := hd
        obtain ⟨u, hu⟩ := hodd_prod
        omega
      exact hval_zero _ hnotdvd
  have hf1 : ∀ k : ℕ, P12657247584871988196.f1 k =
      (if 2 ∣ k ∧ k ≠ 0 then 1 else 0) + 3 := by
    intro k
    have hfeq : P12657247584871988196.f1 k =
        SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors k, p) 2 + 3 := by
      simp [P12657247584871988196.f1, hf2 k]
    rw [hfeq, hvalprod k]
  have ha : ∀ k : ℕ, P12657247584871988196.a k = k / 2 + 3 * (k + 1) := by
    intro k
    induction k with
    | zero =>
      have h0 : P12657247584871988196.a 0 = P12657247584871988196.f1 0 := by
        simp [P12657247584871988196.a]
      rw [h0, hf1 0]
      simp
    | succ k ih =>
      have hsucc : P12657247584871988196.a (k + 1) =
          P12657247584871988196.a k + P12657247584871988196.f1 (k + 1) := by
        simp only [P12657247584871988196.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1)]
      have hkne : k + 1 ≠ 0 := by omega
      by_cases hdvd : 2 ∣ k + 1
      · rw [if_pos ⟨hdvd, hkne⟩]
        omega
      · rw [if_neg (fun h => hdvd h.1)]
        omega
  have hB0 : A047280.P12146941231578351570.a 0 = 3 := by
    simpa [A047280.P12146941231578351570.a] using
      (SequenceMachineLib.rec_of_lt ([3] : List ℤ)
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by norm_num))
  have hB : ∀ m : ℕ, 1 ≤ m → A047280.P12146941231578351570.a m =
      (7 * (m + 1) : ℤ) - A047280.P12146941231578351570.a (m - 1) - 5 := by
    intro m hm
    have hlen : ([3] : List ℤ).length ≤ m := by simpa using hm
    have hlt : m - 1 < m := by omega
    have hrec := SequenceMachineLib.rec_of_le ([3] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) hlen
    simpa [A047280.P12146941231578351570.a, hlt] using hrec
  have hmain : ∀ m : ℕ, (P12657247584871988196.a m : ℤ) =
      A047280.P12146941231578351570.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        rw [ha 0, hB0]
        norm_num
      · have hm1 : 1 ≤ m := hmpos
        rw [hB m hm1, ← ih (m - 1) (by omega), ha m, ha (m - 1)]
        have hdivZ : ((m / 2 : ℕ) : ℤ) + (((m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) - 1 := by
          omega
        have hmZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
        push_cast
        omega
  rw [hmain n]
  simp [A047280]

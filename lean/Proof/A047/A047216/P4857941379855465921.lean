import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, ∏{p}[n, #²])]` -/
theorem A047216.P4857941379855465921.correct : A047216.P4857941379855465921.Spec := by
  unfold P4857941379855465921.Spec
  intro n
  have hf2 : ∀ k, P4857941379855465921.f2 k = k := by
    intro k
    simp [P4857941379855465921.f2]
  have hf1_zero : P4857941379855465921.f1 0 = 1 := by
    simp [P4857941379855465921.f1, hf2]
  have hf1 : ∀ k, k ≠ 0 → P4857941379855465921.f1 k = if 2 ∣ k then 4 else 1 := by
    intro k hk
    have hf1eq : P4857941379855465921.f1 k =
        Nat.gcd 4 (∏ p ∈ Nat.primeFactors k, p ^ 2) := by
      simp [P4857941379855465921.f1, hf2 k]
    rw [hf1eq]
    by_cases h2dvd : 2 ∣ k
    · rw [if_pos h2dvd]
      have h2mem : 2 ∈ Nat.primeFactors k := by
        rw [Nat.mem_primeFactors]
        exact ⟨by norm_num, h2dvd, hk⟩
      have h4dvd : 4 ∣ ∏ p ∈ Nat.primeFactors k, p ^ 2 := by
        have hdvd := Finset.dvd_prod_of_mem (fun p : ℕ => p ^ 2) h2mem
        simpa using hdvd
      exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (by norm_num) h4dvd)
    · rw [if_neg h2dvd]
      have hoddFactors : ∀ p ∈ Nat.primeFactors k, Odd (p ^ 2) := by
        intro p hp
        have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpne2 : p ≠ 2 := by
          rintro rfl
          exact h2dvd (Nat.mem_primeFactors.mp hp).2.1
        have hodd : Odd p := by
          rcases hpprime.eq_two_or_odd with h | h
          · exact absurd h hpne2
          · exact ⟨p / 2, by omega⟩
        exact hodd.pow
      have hoddProd : ∀ s : Finset ℕ, (∀ p ∈ s, Odd (p ^ 2)) →
          Odd (∏ p ∈ s, p ^ 2) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro _
          simp
        | insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha]
          exact Odd.mul (h a (Finset.mem_insert_self a s))
            (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      have hoddM : Odd (∏ p ∈ Nat.primeFactors k, p ^ 2) :=
        hoddProd _ hoddFactors
      have hnot2 : ¬ 2 ∣ (∏ p ∈ Nat.primeFactors k, p ^ 2) := by
        rintro ⟨t, ht⟩
        obtain ⟨u, hu⟩ := hoddM
        omega
      have hg_dvd_pow : Nat.gcd 4 (∏ p ∈ Nat.primeFactors k, p ^ 2) ∣ 2 ^ 2 := by
        simpa using Nat.gcd_dvd_left 4 (∏ p ∈ Nat.primeFactors k, p ^ 2)
      obtain ⟨i, hi_le, hi_eq⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_pow
      interval_cases i
      · simpa using hi_eq
      · have h2dvdM : 2 ∣ (∏ p ∈ Nat.primeFactors k, p ^ 2) := by
          have hdvd := Nat.gcd_dvd_right 4 (∏ p ∈ Nat.primeFactors k, p ^ 2)
          simpa [hi_eq] using hdvd
        exact absurd h2dvdM hnot2
      · have h4dvdM : 4 ∣ (∏ p ∈ Nat.primeFactors k, p ^ 2) := by
          have hdvd := Nat.gcd_dvd_right 4 (∏ p ∈ Nat.primeFactors k, p ^ 2)
          simpa [hi_eq] using hdvd
        have h2dvdM : 2 ∣ (∏ p ∈ Nat.primeFactors k, p ^ 2) :=
          dvd_trans (by norm_num) h4dvdM
        exact absurd h2dvdM hnot2
  have ha : ∀ k, P4857941379855465921.a k = 1 + k + 3 * (k / 2) := by
    intro k
    induction k with
    | zero =>
      simp [P4857941379855465921.a, hf1_zero]
    | succ k ih =>
      have hsucc : P4857941379855465921.a (k + 1) =
          P4857941379855465921.a k + P4857941379855465921.f1 (k + 1) := by
        simp only [P4857941379855465921.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1) (by omega)]
      by_cases hdvd : 2 ∣ k + 1
      · rw [if_pos hdvd]
        omega
      · rw [if_neg hdvd]
        omega
  have hb0 : A047216.P8081485729369326129.a 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1] : List ℤ)
      (fun m (f : ℕ → ℤ) => (5 * (m + 1) : ℤ) - f (m - 1) - 7) (n := 0) (by simp)
    simpa [A047216.P8081485729369326129.a] using h0
  have hb_succ : ∀ n, A047216.P8081485729369326129.a (n + 1) =
      5 * ((n : ℤ) + 2) - A047216.P8081485729369326129.a n - 7 := by
    intro n
    simp only [A047216.P8081485729369326129.a]
    rw [SequenceMachineLib.rec_of_le _ _
      (show ([1] : List ℤ).length ≤ n + 1 by simp)]
    simp only [show n + 1 - 1 = n by omega]
    rw [if_pos (show n < n + 1 by omega)]
    push_cast
    ring
  have hkey : ∀ k, ((P4857941379855465921.a k : ℕ) : ℤ) =
      A047216.P8081485729369326129.a k := by
    intro k
    induction k with
    | zero =>
      simp [ha 0, hb0]
    | succ k ih =>
      by_cases hdvd : 2 ∣ k + 1
      · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        rw [hb_succ k, ← ih, ha (k + 1), ha k, hdiv]
        push_cast
        omega
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        have hk_eq : k = 2 * (k / 2) := by omega
        rw [hb_succ k, ← ih, ha (k + 1), ha k, hdiv]
        push_cast
        omega
  simpa [A047216] using hkey n

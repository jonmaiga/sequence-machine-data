import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3^val(∏{p}[n, #], 3)]` -/
theorem A047223.P16363816524463824953.correct : A047223.P16363816524463824953.Spec := by
  intro n
  have hnotdvd_prod : ∀ s : Finset ℕ, (∀ p ∈ s, ¬ 3 ∣ p) → ¬ 3 ∣ ∏ p ∈ s, p := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro h
        have ha3 : ¬ 3 ∣ a := h a (Finset.mem_insert_self a s)
        have hs : ∀ p ∈ s, ¬ 3 ∣ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
        have ih' : ¬ 3 ∣ ∏ p ∈ s, p := ih hs
        rw [Finset.prod_insert ha]
        intro hdvd
        rcases (Nat.Prime.dvd_mul (show Nat.Prime 3 by norm_num)).mp hdvd with h1 | h1
        · exact ha3 h1
        · exact ih' h1
  have hprime_not : ∀ (k p : ℕ), p ∈ Nat.primeFactors k → p ≠ 3 → ¬ 3 ∣ p := by
    intro k p hp hp3 hdvd
    rw [Nat.mem_primeFactors] at hp
    have hpPrime : Nat.Prime p := hp.1
    rcases hpPrime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · norm_num at h
    · exact hp3 h.symm
  have hval0 : ∀ l : ℕ, ¬ 3 ∣ l → SequenceMachineLib.valuation l 3 = 0 := by
    intro l hl
    simp [SequenceMachineLib.valuation, hl]
  have hval1 : ∀ l : ℕ, 0 < l → 3 ∣ l → ¬ 3 ∣ l / 3 →
      SequenceMachineLib.valuation l 3 = 1 := by
    intro l hl0 hl3 hl3'
    simp [SequenceMachineLib.valuation, hl0, hl3, (hval0 (l / 3) hl3')]
  have hval_prod : ∀ k : ℕ,
      SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors k, p) 3 =
        if k ≠ 0 ∧ 3 ∣ k then 1 else 0 := by
    intro k
    by_cases hk : k ≠ 0 ∧ 3 ∣ k
    · rw [if_pos hk]
      obtain ⟨hk0, hk3⟩ := hk
      have hpos : 0 < ∏ p ∈ Nat.primeFactors k, p := by
        apply Finset.prod_pos
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hpPrime : Nat.Prime p := hp.1
        have h2le : 2 ≤ p := hpPrime.two_le
        omega
      have hmem : 3 ∈ Nat.primeFactors k := by
        rw [Nat.mem_primeFactors]
        exact ⟨by norm_num, hk3, hk0⟩
      have hprod_eq : (∏ p ∈ Nat.primeFactors k, p) =
          3 * ∏ p ∈ (Nat.primeFactors k).erase 3, p :=
        (Finset.mul_prod_erase (Nat.primeFactors k) (fun p => p) hmem).symm
      have hdvd : 3 ∣ ∏ p ∈ Nat.primeFactors k, p := ⟨_, hprod_eq⟩
      have hnot : ¬ 3 ∣ (∏ p ∈ Nat.primeFactors k, p) / 3 := by
        have heq : (3 * ∏ p ∈ (Nat.primeFactors k).erase 3, p) / 3 =
            ∏ p ∈ (Nat.primeFactors k).erase 3, p :=
          Nat.mul_div_cancel_left _ (by norm_num)
        rw [hprod_eq, heq]
        apply hnotdvd_prod
        intro p hp
        rw [Finset.mem_erase] at hp
        exact hprime_not k p hp.2 hp.1
      exact hval1 _ hpos hdvd hnot
    · rw [if_neg hk]
      apply hval0
      apply hnotdvd_prod
      intro p hp
      apply hprime_not k p hp
      intro hpeq
      apply hk
      rw [Nat.mem_primeFactors] at hp
      refine ⟨hp.2.2, ?_⟩
      rw [← hpeq]
      exact hp.2.1
  have hf1 : ∀ k : ℕ, P16363816524463824953.f1 k =
      if k ≠ 0 ∧ 3 ∣ k then 3 else 1 := by
    intro k
    have hdef : P16363816524463824953.f1 k =
        3 ^ SequenceMachineLib.valuation (∏ p ∈ Nat.primeFactors k, p) 3 := by
      simp [P16363816524463824953.f1, P16363816524463824953.f2]
    rw [hdef, hval_prod k]
    by_cases hk : k ≠ 0 ∧ 3 ∣ k <;> simp [hk]
  have hRHS : ∀ m : ℕ, A047223 (m + 1) =
      2 * ⌊(m : ℚ) / 3⌋ + ((m : ℤ) + 1) := by
    intro m
    simp [A047223, P7534616584620956338.a]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have h : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by
        have hnat : 3 * (m / 3) ≤ m := by omega
        exact_mod_cast hnat
      linarith
    · have h : (m : ℚ) < (3 : ℚ) * (((m / 3 : ℕ) : ℚ) + 1) := by
        have hnat : m < 3 * (m / 3 + 1) := by omega
        exact_mod_cast hnat
      linarith
  have ha_def : ∀ m : ℕ, P16363816524463824953.a m =
      ∑ j ∈ Finset.range (m + 1), P16363816524463824953.f1 j := by
    intro m
    simp [P16363816524463824953.a]
  induction n with
  | zero =>
      have ha0 : P16363816524463824953.a 0 = 1 := by
        rw [ha_def 0, Finset.sum_range_succ, Finset.sum_range_zero, hf1 0]; simp
      rw [ha0, hRHS 0, hfloor 0]; norm_num
  | succ n ih =>
      have hsumNat : P16363816524463824953.a (n + 1) =
          P16363816524463824953.a n + P16363816524463824953.f1 (n + 1) := by
        rw [ha_def (n + 1), ha_def n, Finset.sum_range_succ]
      have hsum : (P16363816524463824953.a (n + 1) : ℤ) =
          (P16363816524463824953.a n : ℤ) + (P16363816524463824953.f1 (n + 1) : ℤ) := by
        rw [hsumNat]
        push_cast
        ring
      rw [hsum, ih, hRHS (n + 1), hRHS n, hf1 (n + 1), hfloor (n + 1), hfloor n]
      by_cases hd : 3 ∣ n + 1
      · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        rw [if_pos ⟨by omega, hd⟩, hdiv]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [if_neg (fun h => hd h.2), hdiv]
        push_cast
        ring

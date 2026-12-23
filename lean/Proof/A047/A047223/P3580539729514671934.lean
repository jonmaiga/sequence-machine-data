import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3^∑{p}[n, val(#, 3)]]` -/
theorem A047223.P3580539729514671934.correct : A047223.P3580539729514671934.Spec := by
  intro n
  have hf2 : ∀ k, P3580539729514671934.f2 k = k := by
    intro k
    simp [P3580539729514671934.f2]
  have hval : ∀ k p, p ∈ Nat.primeFactors k →
      SequenceMachineLib.valuation p 3 = if p = 3 then 1 else 0 := by
    intro k p hp
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    by_cases hp3 : p = 3
    · subst hp3
      norm_num [SequenceMachineLib.valuation]
    · have h3prime : Nat.Prime 3 := by norm_num
      have hndvd : ¬ 3 ∣ p := by
        intro hd
        have h3p : 3 ∣ p := hd
        have hpeq : 3 = p := (Nat.prime_dvd_prime_iff_eq h3prime hpprime).mp h3p
        exact hp3 hpeq.symm
      have hcond : ¬ (2 ≤ 3 ∧ 0 < p ∧ 3 ∣ p) := fun h => hndvd h.2.2
      rw [if_neg hp3, SequenceMachineLib.valuation.eq_1, dif_neg hcond]
  have hf1mem : ∀ k, P3580539729514671934.f1 k =
      if 3 ∈ Nat.primeFactors k then 3 else 1 := by
    intro k
    have hsum : P3580539729514671934.f1 k =
        3 ^ (∑ p ∈ Nat.primeFactors k, SequenceMachineLib.valuation p 3) := by
      simp [P3580539729514671934.f1, hf2 k]
    rw [hsum]
    by_cases h3mem : 3 ∈ Nat.primeFactors k
    · rw [if_pos h3mem]
      have h3val : SequenceMachineLib.valuation (3 : ℕ) 3 = 1 := by
        have hv := hval k 3 h3mem
        simpa using hv
      have hsingle : (∑ p ∈ Nat.primeFactors k,
          SequenceMachineLib.valuation p 3) =
          SequenceMachineLib.valuation (3 : ℕ) 3 := by
        apply Finset.sum_eq_single 3
        · intro p hp hpne
          rw [hval k p hp, if_neg hpne]
        · intro hnot
          exact absurd h3mem hnot
      rw [hsingle, h3val]
      norm_num
    · rw [if_neg h3mem]
      have hzero : (∑ p ∈ Nat.primeFactors k,
          SequenceMachineLib.valuation p 3) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [hval k p hp]
        have hpne : p ≠ 3 := by
          rintro rfl
          exact h3mem hp
        simp [hpne]
      rw [hzero]
      simp
  have hf1 : ∀ k, P3580539729514671934.f1 k =
      if 3 ∣ k ∧ k ≠ 0 then 3 else 1 := by
    intro k
    have hiff : (3 ∈ Nat.primeFactors k) ↔ (3 ∣ k ∧ k ≠ 0) := by
      constructor
      · intro h
        exact ⟨(Nat.mem_primeFactors.mp h).2.1, (Nat.mem_primeFactors.mp h).2.2⟩
      · rintro ⟨hd, hk⟩
        rw [Nat.mem_primeFactors]
        exact ⟨by norm_num, hd, hk⟩
    by_cases h : 3 ∣ k ∧ k ≠ 0
    · rw [hf1mem k, if_pos (hiff.mpr h), if_pos h]
    · rw [hf1mem k, if_neg (fun hm => h (hiff.mp hm)), if_neg h]
  have ha : ∀ k, P3580539729514671934.a k = (k + 1) + 2 * (k / 3) := by
    intro k
    induction k with
    | zero =>
      have h0 : P3580539729514671934.a 0 = P3580539729514671934.f1 0 := by
        simp [P3580539729514671934.a]
      rw [h0, hf1 0]
      simp
    | succ k ih =>
      have hsucc : P3580539729514671934.a (k + 1) =
          P3580539729514671934.a k + P3580539729514671934.f1 (k + 1) := by
        simp only [P3580539729514671934.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1)]
      have hkne : k + 1 ≠ 0 := by omega
      by_cases hdvd : 3 ∣ k + 1
      · rw [if_pos ⟨hdvd, hkne⟩]
        omega
      · rw [if_neg (fun h => hdvd h.1)]
        omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hle : (n / 3) * 3 ≤ n := Nat.div_mul_le_self n 3
      exact_mod_cast hle
    · simp only [Int.cast_natCast]
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have hlt : n < (n / 3 + 1) * 3 := by omega
      exact_mod_cast hlt
  have hA : A047223 (n + 1) =
      2 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ) := by
    simp [A047223, A047223.P7534616584620956338.a]
  rw [hA, ha n, hfloor]
  push_cast
  ring

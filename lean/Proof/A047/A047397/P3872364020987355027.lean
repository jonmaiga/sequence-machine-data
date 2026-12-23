import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-and(2, n+1)/gcd(2, n+1)` -/
theorem A047397.P3872364020987355027.correct : A047397.P3872364020987355027.Spec := by
  intro n
  have hland : ∀ m : ℕ, Nat.land 2 m = 2 * ((m / 2) % 2) := by
    intro m
    have h2test : ∀ i : ℕ, i ≠ 1 → Nat.testBit 2 i = false := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        decide
      · have hi2 : 2 ≤ i := by omega
        have hpow : (2 : ℕ) ^ 2 ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi2
        norm_num at hpow
        have hdiv : 2 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hdiv]
    rcases (show (m / 2) % 2 = 0 ∨ (m / 2) % 2 = 1 by omega) with hm | hm
    · have hb : m.testBit 1 = false := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hm]
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i = 1
      · subst hi
        simp [hb, hm]
      · simp [hi, hm, h2test i hi]
    · have hb : m.testBit 1 = true := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hm]
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i = 1
      · subst hi
        simp [hb, hm]
      · simp [hi, hm, h2test i hi]
  have hgcd : ∀ m : ℕ, Nat.gcd 2 m = 2 - m % 2 := by
    intro m
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨k, hk⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
      subst hk
      have hg : Nat.gcd 2 (2 * k) = 2 := by
        apply Nat.dvd_antisymm (Nat.gcd_dvd_left 2 (2 * k))
        exact Nat.dvd_gcd dvd_rfl ⟨k, rfl⟩
      rw [hg, hm]
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
        rw [Nat.gcd_rec, show (2 * k + 1) % 2 = 1 by omega]
        decide
      rw [hg, show (2 * k + 1) % 2 = 1 by omega]
  have hval : ∀ m : ℕ, (Nat.land 2 m : ℚ) / (Nat.gcd 2 m : ℚ) =
      if m % 4 = 2 then 1 else if m % 4 = 3 then 2 else 0 := by
    intro m
    rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with hm | hm | hm | hm
    · have e1 : (m / 2) % 2 = 0 := by omega
      have e2 : m % 2 = 0 := by omega
      rw [hland m, hgcd m, e1, e2, hm]
      norm_num
    · have e1 : (m / 2) % 2 = 0 := by omega
      have e2 : m % 2 = 1 := by omega
      rw [hland m, hgcd m, e1, e2, hm]
      norm_num
    · have e1 : (m / 2) % 2 = 1 := by omega
      have e2 : m % 2 = 0 := by omega
      rw [hland m, hgcd m, e1, e2, hm]
      norm_num
    · have e1 : (m / 2) % 2 = 1 := by omega
      have e2 : m % 2 = 1 := by omega
      rw [hland m, hgcd m, e1, e2, hm]
      norm_num
  have hb0 : A047397.P16389520956584538391.a 0 = 0 := by
    simp [A047397.P16389520956584538391.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A047397.P16389520956584538391.a 1 = 1 := by
    simp [A047397.P16389520956584538391.a, SequenceMachineLib.rec_of_lt]
  have hb2 : A047397.P16389520956584538391.a 2 = 2 := by
    simp [A047397.P16389520956584538391.a, SequenceMachineLib.rec_of_lt]
  have hb3 : A047397.P16389520956584538391.a 3 = 6 := by
    simp [A047397.P16389520956584538391.a, SequenceMachineLib.rec_of_lt]
  have hb4 : A047397.P16389520956584538391.a 4 = 8 := by
    simp [A047397.P16389520956584538391.a, SequenceMachineLib.rec_of_lt]
  show (2 * (n : ℚ) - (Nat.land 2 (n + 1) : ℚ) / (Nat.gcd 2 (n + 1) : ℚ)) =
    ((A047397.P16389520956584538391.a n : ℤ) : ℚ)
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 5
  · interval_cases n <;> rw [hland, hgcd] <;> norm_num [hb0, hb1, hb2, hb3, hb4]
  · have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have hle : ([0, 1, 2, 6, 8] : List ℤ).length ≤ n := by
      show 5 ≤ n
      omega
    have hrec : A047397.P16389520956584538391.a n =
        A047397.P16389520956584538391.a (n - 1) +
        A047397.P16389520956584538391.a (n - 4) -
        A047397.P16389520956584538391.a (n - 5) := by
      unfold A047397.P16389520956584538391.a
      rw [SequenceMachineLib.rec_of_le _ _ hle]
      simp [h1, h4, h5]
    have ih1 : (2 * ((n - 1 : ℕ) : ℚ) -
        (Nat.land 2 ((n - 1) + 1) : ℚ) / (Nat.gcd 2 ((n - 1) + 1) : ℚ)) =
        (A047397.P16389520956584538391.a (n - 1) : ℚ) := ih (n - 1) h1
    have ih4 : (2 * ((n - 4 : ℕ) : ℚ) -
        (Nat.land 2 ((n - 4) + 1) : ℚ) / (Nat.gcd 2 ((n - 4) + 1) : ℚ)) =
        (A047397.P16389520956584538391.a (n - 4) : ℚ) := ih (n - 4) h4
    have ih5 : (2 * ((n - 5 : ℕ) : ℚ) -
        (Nat.land 2 ((n - 5) + 1) : ℚ) / (Nat.gcd 2 ((n - 5) + 1) : ℚ)) =
        (A047397.P16389520956584538391.a (n - 5) : ℚ) := ih (n - 5) h5
    rw [hrec]
    push_cast
    rw [← ih1, ← ih4, ← ih5]
    have e4 : ((n - 4) + 1) % 4 = (n + 1) % 4 := by omega
    have e5 : ((n - 5) + 1) % 4 = ((n - 1) + 1) % 4 := by omega
    rw [hval, hval, hval, hval, e4, e5]
    push_cast [Nat.cast_sub (show (1 : ℕ) ≤ n by omega),
      Nat.cast_sub (show (4 : ℕ) ≤ n by omega),
      Nat.cast_sub (show (5 : ℕ) ≤ n by omega)]
    ring

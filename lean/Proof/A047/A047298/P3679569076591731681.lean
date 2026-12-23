import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, C(n+1, 3))]-1` -/
theorem A047298.P3679569076591731681.correct : A047298.P3679569076591731681.Spec := by
  have hceil : ∀ (x : ℚ) (z : ℤ), (z : ℚ) - 1 < x → x ≤ (z : ℚ) → ⌈x⌉ = z := by
    intro x z h1 h2
    exact Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  have hpar : ∀ m : ℕ, Nat.choose m 2 % 2 =
        (if m % 4 = 2 ∨ m % 4 = 3 then 1 else 0) ∧
      Nat.choose m 3 % 2 = (if m % 4 = 3 then 1 else 0) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      obtain ⟨ih2, ih3⟩ := ih
      have hsucc2 : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
        have h := Nat.choose_succ_succ m 1
        simp [Nat.choose_one_right] at h
        omega
      have hsucc3 : Nat.choose (m + 1) 3 = Nat.choose m 3 + Nat.choose m 2 := by
        have h := Nat.choose_succ_succ m 2
        simp at h
        omega
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
        have hlt := Nat.mod_lt m (show 0 < 4 by norm_num)
        omega
      rcases hmod with hm | hm | hm | hm
      · have hm1 : (m + 1) % 4 = 1 := by omega
        simp [hm] at ih2 ih3
        constructor
        · simp [hm1]
          omega
        · simp [hm1]
          omega
      · have hm1 : (m + 1) % 4 = 2 := by omega
        simp [hm] at ih2 ih3
        constructor
        · simp [hm1]
          omega
        · simp [hm1]
          omega
      · have hm1 : (m + 1) % 4 = 3 := by omega
        simp [hm] at ih2 ih3
        constructor
        · simp [hm1]
          omega
        · simp [hm1]
          omega
      · have hm1 : (m + 1) % 4 = 0 := by omega
        simp [hm] at ih2 ih3
        constructor
        · simp [hm1]
          omega
        · simp [hm1]
          omega
  have hf : ∀ j : ℕ, P3679569076591731681.f1 j =
        if j % 4 = 2 then 1 else 2 := by
    intro j
    by_cases hc : j % 4 = 2
    · have hm : (j + 1) % 4 = 3 := by omega
      have hodd : Nat.choose (j + 1) 3 % 2 = 1 := by
        simpa [hm] using (hpar (j + 1)).2
      have hg : Nat.gcd 2 (Nat.choose (j + 1) 3) = 1 := by
        rw [Nat.gcd_rec 2 (Nat.choose (j + 1) 3), hodd]
        decide
      simp only [P3679569076591731681.f1, SequenceMachineLib.memo_apply, hg]
      rw [if_pos hc]
    · have hm : ¬ (j + 1) % 4 = 3 := by omega
      have heven : Nat.choose (j + 1) 3 % 2 = 0 := by
        simpa [hm] using (hpar (j + 1)).2
      have hg : Nat.gcd 2 (Nat.choose (j + 1) 3) = 2 := by
        rw [Nat.gcd_rec 2 (Nat.choose (j + 1) 3), heven]
        decide
      simp only [P3679569076591731681.f1, SequenceMachineLib.memo_apply, hg]
      rw [if_neg hc]
  have hBform : ∀ n : ℕ, P550719812268701662.a n =
      2 * (n : ℤ) + 1 - (((n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
      have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
      omega
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 0 := ⟨n / 4, by omega⟩
      subst hk
      have hinner : ⌈(7 * ((4 * k + 0 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 1 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have houter : ⌈(((14 * (k : ℤ) + 1 : ℤ) : ℚ)) / 2⌉ = 7 * (k : ℤ) + 1 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have hdiv : (4 * k + 0 + 2) / 4 = k := by omega
      simp only [P550719812268701662.a, SequenceMachineLib.memo_apply]
      rw [hinner, houter, hdiv]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      subst hk
      have hinner : ⌈(7 * ((4 * k + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 5 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have houter : ⌈(((14 * (k : ℤ) + 5 : ℤ) : ℚ)) / 2⌉ = 7 * (k : ℤ) + 3 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have hdiv : (4 * k + 1 + 2) / 4 = k := by omega
      simp only [P550719812268701662.a, SequenceMachineLib.memo_apply]
      rw [hinner, houter, hdiv]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      subst hk
      have hinner : ⌈(7 * ((4 * k + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 8 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have houter : ⌈(((14 * (k : ℤ) + 8 : ℤ) : ℚ)) / 2⌉ = 7 * (k : ℤ) + 4 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have hdiv : (4 * k + 2 + 2) / 4 = k + 1 := by omega
      simp only [P550719812268701662.a, SequenceMachineLib.memo_apply]
      rw [hinner, houter, hdiv]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      subst hk
      have hinner : ⌈(7 * ((4 * k + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 12 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have houter : ⌈(((14 * (k : ℤ) + 12 : ℤ) : ℚ)) / 2⌉ = 7 * (k : ℤ) + 6 := by
        apply hceil
        · push_cast
          linarith
        · push_cast
          linarith
      have hdiv : (4 * k + 3 + 2) / 4 = k + 1 := by omega
      simp only [P550719812268701662.a, SequenceMachineLib.memo_apply]
      rw [hinner, houter, hdiv]
      push_cast
      ring
  have hmain : ∀ n : ℕ, P3679569076591731681.a n =
      2 * (n : ℤ) + 1 - (((n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      have hf0 : P3679569076591731681.f1 0 = 2 := by simpa using hf 0
      have h1 : P3679569076591731681.a 0 =
          (P3679569076591731681.f1 0 : ℤ) - 1 := by
        simp [P3679569076591731681.a]
      rw [h1, hf0]
      norm_num
    | succ n ih =>
      have ha_succ : ∀ m : ℕ, P3679569076591731681.a (m + 1) =
          P3679569076591731681.a m + (P3679569076591731681.f1 (m + 1) : ℤ) := by
        intro m
        simp only [P3679569076591731681.a, SequenceMachineLib.memo_apply]
        rw [show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ]
        push_cast
        ring
      rw [ha_succ n, ih, hf (n + 1)]
      by_cases hc : (n + 1) % 4 = 2
      · have hdiv : (n + 1 + 2) / 4 = (n + 2) / 4 + 1 := by omega
        rw [if_pos hc, hdiv]
        push_cast
        ring
      · have hdiv : (n + 1 + 2) / 4 = (n + 2) / 4 := by omega
        rw [if_neg hc, hdiv]
        push_cast
        ring
  intro n
  simp only [A047298]
  rw [show n + 1 - 1 = n by omega, hmain n, hBform n]

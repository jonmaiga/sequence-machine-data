import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[sqrt(dr(∑[n]²))]+1` -/
theorem A047387.P10579950134571750798.correct : A047387.P10579950134571750798.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P10579950134571750798.f2 j = j := by
    intro j
    simp only [P10579950134571750798.f2, SequenceMachineLib.memo_apply]
  have hsum_mul : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp [hf2]
    | succ n ih =>
      rw [Finset.sum_range_succ, hf2 (n + 1), add_mul, ih]
      ring
  have hSmod : ∀ n : ℕ,
      ((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2) % 9 =
        if n % 3 = 1 then 1 else 0 := by
    intro n
    have hsq : ((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2) * 4 =
        (n * (n + 1)) ^ 2 := by
      have h := hsum_mul n
      rw [← h]
      ring
    have hYgen : ((n * (n + 1)) ^ 2) % 9 =
        (((n % 9) * ((n % 9) + 1)) ^ 2) % 9 := by
      have hmn : n ≡ n % 9 [MOD 9] := (Nat.mod_modEq n 9).symm
      have hprod : n * (n + 1) ≡ (n % 9) * ((n % 9) + 1) [MOD 9] :=
        hmn.mul (hmn.add (Nat.ModEq.refl 1))
      have hpow := hprod.pow 2
      exact hpow
    have hcases : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
        n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
      have hlt := Nat.mod_lt n (show (0 : ℕ) < 9 by norm_num)
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
    · rw [h] at hYgen
      norm_num at hYgen
      split_ifs <;> omega
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    have h9eq : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h9eq, Real.sqrt_sq (by norm_num)]
  have hf1 : ∀ n : ℕ, P10579950134571750798.f1 n =
      if n = 0 then (0 : ℝ) else if n % 3 = 1 then 1 else 3 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl]
      simp [P10579950134571750798.f1, hf2, SequenceMachineLib.digitalRoot]
    · rw [if_neg hn0]
      have hsum := hsum_mul n
      have hSpos : 0 < ∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j := by
        have hpos : 0 < n * (n + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      have hpos2 : 0 < (∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2 :=
        pow_pos hSpos 2
      have hne : (((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2 : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast hpos2.ne'
      by_cases hn3 : n % 3 = 1
      · rw [if_pos hn3]
        have hmod1 : ((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2) % 9 = 1 := by
          simpa [hn3] using hSmod n
        have hdr : SequenceMachineLib.digitalRoot
            (((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2 : ℕ) : ℤ) = 1 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne]
          simp only [Int.natAbs_natCast]
          omega
        simp only [P10579950134571750798.f1, SequenceMachineLib.memo_apply, hdr]
        norm_num
      · rw [if_neg hn3]
        have hmod0 : ((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2) % 9 = 0 := by
          simpa [hn3] using hSmod n
        have hdr : SequenceMachineLib.digitalRoot
            (((∑ j ∈ Finset.range (n + 1), P10579950134571750798.f2 j) ^ 2 : ℕ) : ℤ) = 9 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne]
          simp only [Int.natAbs_natCast]
          omega
        simp only [P10579950134571750798.f1, SequenceMachineLib.memo_apply, hdr]
        norm_num [hsqrt9]
  have ha_eq : ∀ n : ℕ, P10579950134571750798.a n =
      (∑ j ∈ Finset.range (n + 1), P10579950134571750798.f1 j) + 1 := by
    intro n
    simp only [P10579950134571750798.a, SequenceMachineLib.memo_apply]
  have hf10 : P10579950134571750798.f1 0 = 0 := by simp [hf1 0]
  have hf11 : P10579950134571750798.f1 1 = 1 := by simp [hf1 1]
  have hf12 : P10579950134571750798.f1 2 = 3 := by simp [hf1 2]
  have hf13 : P10579950134571750798.f1 3 = 3 := by simp [hf1 3]
  have hC0 : P10579950134571750798.a 0 = 1 := by
    norm_num [ha_eq, Finset.sum_range_succ, hf10]
  have hC1 : P10579950134571750798.a 1 = 2 := by
    norm_num [ha_eq, Finset.sum_range_succ, hf10, hf11]
  have hC2 : P10579950134571750798.a 2 = 5 := by
    norm_num [ha_eq, Finset.sum_range_succ, hf10, hf11, hf12]
  have hC3 : P10579950134571750798.a 3 = 8 := by
    norm_num [ha_eq, Finset.sum_range_succ, hf10, hf11, hf12, hf13]
  have hstep : ∀ k : ℕ, P10579950134571750798.a (k + 1) =
      P10579950134571750798.a k + P10579950134571750798.f1 (k + 1) := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
    ring
  have hCrec : ∀ n : ℕ, 4 ≤ n → P10579950134571750798.a n =
      P10579950134571750798.a (n - 1) + P10579950134571750798.a (n - 3) -
        P10579950134571750798.a (n - 4) := by
    intro n hn
    have e1 : P10579950134571750798.a n =
        P10579950134571750798.a (n - 1) + P10579950134571750798.f1 n := by
      have h := hstep (n - 1)
      rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
    have e2 : P10579950134571750798.a (n - 3) =
        P10579950134571750798.a (n - 4) + P10579950134571750798.f1 (n - 3) := by
      have h := hstep (n - 4)
      have heq : n - 4 + 1 = n - 3 := by omega
      rwa [heq] at h
    have hper : P10579950134571750798.f1 n = P10579950134571750798.f1 (n - 3) := by
      have hn0 : ¬ n = 0 := by omega
      have hn30 : ¬ n - 3 = 0 := by omega
      rw [hf1 n, hf1 (n - 3), if_neg hn0, if_neg hn30]
      by_cases hc : n % 3 = 1
      · have hc2 : (n - 3) % 3 = 1 := by omega
        rw [if_pos hc, if_pos hc2]
      · have hc2 : ¬ (n - 3) % 3 = 1 := by omega
        rw [if_neg hc, if_neg hc2]
    rw [e1, hper, e2]
    ring
  have hB0 : A047387.P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB1 : A047387.P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB2 : A047387.P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB3 : A047387.P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hBrec : ∀ n : ℕ, 4 ≤ n → A047387.P11567559832869142688.a n =
      A047387.P11567559832869142688.a (n - 1) + A047387.P11567559832869142688.a (n - 3) -
        A047387.P11567559832869142688.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ)
      (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    simpa [A047387.P11567559832869142688.a, hlt1, hlt3, hlt4] using h
  have hmain : ∀ n : ℕ, P10579950134571750798.a n =
      (A047387.P11567559832869142688.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hC0, hB0]
          norm_num
        · rw [hC1, hB1]
          norm_num
        · rw [hC2, hB2]
          norm_num
        · rw [hC3, hB3]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        rw [hCrec n hn4, hBrec n hn4]
        push_cast
        rw [ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
  have htarget : A047387 (n + 1) = A047387.P11567559832869142688.a n := by
    simp [A047387]
  rw [htarget]
  exact hmain n

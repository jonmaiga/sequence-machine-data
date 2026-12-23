import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[sqrt(dr(∑[n]^dr(n)))]` -/
theorem A047387.P9734785982655938005.correct : A047387.P9734785982655938005.Spec := by
  intro n
  have hdecomp : ∀ j : ℕ, ∃ q r : ℕ, r < 9 ∧ j = 9 * q + r := by
    intro j
    refine ⟨j / 9, j % 9, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hS : ∀ j : ℕ, 2 * (∑ i ∈ Finset.range (j + 1), i) = j * (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        linear_combination ih
  have hmod9 : ∀ j : ℕ, (∑ i ∈ Finset.range (j + 1), i) % 9 =
      (∑ i ∈ Finset.range (j % 9 + 1), i) % 9 := by
    intro j
    obtain ⟨q, r, hr, hj⟩ := hdecomp j
    have hj9 : j % 9 = r := by omega
    have h1 := hS j
    have h2 := hS r
    have hdiff : j * (j + 1) = r * (r + 1) + 9 * (q * (9 * q + 2 * r + 1)) := by
      rw [hj]
      ring
    rw [hj9]
    omega
  have hdig_nat : ∀ x : ℕ, 0 < x → SequenceMachineLib.digitalRoot ((x : ℤ)) =
      if x % 9 = 0 then 9 else x % 9 := by
    intro x hx
    have hxne : x ≠ 0 := by omega
    have hx0 : ((x : ℤ) ≠ 0) := by simp [hxne]
    have hnat : ((x : ℤ).natAbs) = x := by simp
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hx0, hnat]
    split_ifs with h <;> omega
  have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
    have h : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h]
    exact Real.sqrt_sq (by norm_num)
  have hf : ∀ j : ℕ, P9734785982655938005.f1 j =
      if j = 0 then (1 : ℝ) else if j % 3 = 1 then 1 else 3 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [P9734785982655938005.f1, P9734785982655938005.f2, SequenceMachineLib.memo_apply]
      norm_num [SequenceMachineLib.digitalRoot, Finset.sum_range_succ]
    · have hjpos : 0 < j := by omega
      obtain ⟨q, r, hr, hj⟩ := hdecomp j
      have hj9 : j % 9 = r := by omega
      have hj3 : j % 3 = r % 3 := by omega
      have he : SequenceMachineLib.digitalRoot (j : ℤ) = if r = 0 then 9 else r := by
        rw [hdig_nat j hjpos, hj9]
      have hTmod_r : (∑ i ∈ Finset.range (j + 1), i) % 9 =
          (∑ i ∈ Finset.range (r + 1), i) % 9 := by
        have h := hmod9 j
        rwa [hj9] at h
      have hTpos : 0 < ∑ i ∈ Finset.range (j + 1), i := by
        have h := hS j
        have hp : 0 < j * (j + 1) := Nat.mul_pos hjpos (by omega)
        omega
      have hpowpos : 0 < (∑ i ∈ Finset.range (j + 1), i) ^
          SequenceMachineLib.digitalRoot (j : ℤ) := Nat.pow_pos hTpos
      have hpowmod : ((∑ i ∈ Finset.range (j + 1), i) ^
          SequenceMachineLib.digitalRoot (j : ℤ)) % 9 =
          (((∑ i ∈ Finset.range (r + 1), i) % 9) ^ (if r = 0 then 9 else r)) % 9 := by
        rw [Nat.pow_mod, he, hTmod_r]
      have hdrpow : SequenceMachineLib.digitalRoot
          (((∑ i ∈ Finset.range (j + 1), i) ^
            SequenceMachineLib.digitalRoot (j : ℤ) : ℕ) : ℤ) =
          if ((∑ i ∈ Finset.range (j + 1), i) ^
            SequenceMachineLib.digitalRoot (j : ℤ)) % 9 = 0 then 9
          else ((∑ i ∈ Finset.range (j + 1), i) ^
            SequenceMachineLib.digitalRoot (j : ℤ)) % 9 :=
        hdig_nat _ hpowpos
      simp only [P9734785982655938005.f1, P9734785982655938005.f2, SequenceMachineLib.memo_apply]
      rw [hdrpow, hpowmod, hj3, if_neg hj0]
      interval_cases r <;> norm_num [Finset.sum_range_succ, hsqrt9]
  have hf0 : P9734785982655938005.f1 0 = 1 := by
    rw [hf 0]
    norm_num
  have hf1v : P9734785982655938005.f1 1 = 1 := by
    rw [hf 1]
    norm_num
  have hf2v : P9734785982655938005.f1 2 = 3 := by
    rw [hf 2]
    norm_num
  have hf3v : P9734785982655938005.f1 3 = 3 := by
    rw [hf 3]
    norm_num
  have hperiod : ∀ j : ℕ, 1 ≤ j → P9734785982655938005.f1 (j + 3) =
      P9734785982655938005.f1 j := by
    intro j hj
    have hmod : (j + 3) % 3 = j % 3 := by omega
    rw [hf (j + 3), hf j, hmod]
    simp [show j ≠ 0 by omega, show j + 3 ≠ 0 by omega]
  have ha_succ : ∀ k : ℕ, P9734785982655938005.a (k + 1) =
      P9734785982655938005.a k + P9734785982655938005.f1 (k + 1) := by
    intro k
    simp only [P9734785982655938005.a, SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ (fun j => P9734785982655938005.f1 j) (k + 1)
  have ha0 : P9734785982655938005.a 0 = 1 := by
    simp only [P9734785982655938005.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have ha1 : P9734785982655938005.a 1 = 2 := by
    have h := ha_succ 0
    simp only [ha0, hf1v] at h
    linarith
  have ha2 : P9734785982655938005.a 2 = 5 := by
    have h := ha_succ 1
    simp only [ha1, hf2v] at h
    linarith
  have ha3 : P9734785982655938005.a 3 = 8 := by
    have h := ha_succ 2
    simp only [ha2, hf3v] at h
    linarith
  have hB0 : A047387.P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB1 : A047387.P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB2 : A047387.P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hB3 : A047387.P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hBrec : ∀ n : ℕ, 4 ≤ n → A047387.P11567559832869142688.a n =
      A047387.P11567559832869142688.a (n - 1) +
      A047387.P11567559832869142688.a (n - 3) -
      A047387.P11567559832869142688.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simpa [A047387.P11567559832869142688.a, h1, h2, h3] using h
  have hmain : ∀ n : ℕ, P9734785982655938005.a n =
      (A047387.P11567559832869142688.a n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        by_cases hn4 : n < 4
        · interval_cases n <;>
            norm_num [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
        · push_neg at hn4
          have step1 : P9734785982655938005.a n =
              P9734785982655938005.a (n - 1) + P9734785982655938005.f1 n := by
            have h := ha_succ (n - 1)
            rwa [show n - 1 + 1 = n by omega] at h
          have step3 : P9734785982655938005.a (n - 3) =
              P9734785982655938005.a (n - 4) + P9734785982655938005.f1 (n - 3) := by
            have h := ha_succ (n - 4)
            rwa [show n - 4 + 1 = n - 3 by omega] at h
          have ih1 := ih (n - 1) (by omega)
          have ih3 := ih (n - 3) (by omega)
          have ih4 := ih (n - 4) (by omega)
          have hper : P9734785982655938005.f1 n = P9734785982655938005.f1 (n - 3) := by
            have h := hperiod (n - 3) (by omega)
            rwa [show n - 3 + 3 = n by omega] at h
          have hBR : (A047387.P11567559832869142688.a n : ℝ) =
              (A047387.P11567559832869142688.a (n - 1) : ℝ) +
              (A047387.P11567559832869142688.a (n - 3) : ℝ) -
              (A047387.P11567559832869142688.a (n - 4) : ℝ) := by
            rw [hBrec n hn4]
            push_cast
            ring
          rw [step1, ih1, hBR, ← ih3, ← ih4]
          linarith [step3, hper]
  rw [hmain n]
  simp [A047387]

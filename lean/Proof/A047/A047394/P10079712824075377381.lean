import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]-2` with `a(0)=2, a(1)=1, a(2)=5` -/
theorem A047394.P10079712824075377381.correct : A047394.P10079712824075377381.Spec := by
  intro n
  have hf0 : P10079712824075377381.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P10079712824075377381.f1] using h
  have hf1 : P10079712824075377381.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P10079712824075377381.f1] using h
  have hf2 : P10079712824075377381.f1 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P10079712824075377381.f1] using h
  have hFrec : ∀ k, 3 ≤ k → P10079712824075377381.f1 k = SequenceMachineLib.digitalRoot (P10079712824075377381.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P10079712824075377381.f1, hlt] using h
  have hFform : ∀ k, P10079712824075377381.f1 k = if k % 3 = 0 then 2 else if k % 3 = 1 then 1 else 5 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> simp [hf0, hf1, hf2]
      · have hk3 : 3 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk3, ih']
        by_cases h0 : (k - 3) % 3 = 0
        · have hk0 : k % 3 = 0 := by omega
          simp [h0, hk0]
          norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h1 : (k - 3) % 3 = 1
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 = 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
  have hf3 : P10079712824075377381.f1 3 = 2 := by
    rw [hFform 3]
    norm_num
  have hA_apply : ∀ n, P10079712824075377381.a n = ((∑ j ∈ Finset.range (n + 1), P10079712824075377381.f1 j : ℕ) : ℤ) - 2 := by
    intro n
    simp [P10079712824075377381.a]
  have hAstep : ∀ n, 1 ≤ n → P10079712824075377381.a n = P10079712824075377381.a (n - 1) + (P10079712824075377381.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hArec : ∀ n, 4 ≤ n → P10079712824075377381.a n = P10079712824075377381.a (n - 1) + P10079712824075377381.a (n - 3) - P10079712824075377381.a (n - 4) := by
    intro n hn
    have hfper : P10079712824075377381.f1 n = P10079712824075377381.f1 (n - 3) := by
      rw [hFform n, hFform (n - 3)]
      have hm : (n - 3) % 3 = n % 3 := by omega
      rw [hm]
    have hfperZ : (P10079712824075377381.f1 n : ℤ) = (P10079712824075377381.f1 (n - 3) : ℤ) := by exact_mod_cast hfper
    have step1 := hAstep n (by omega)
    have step2 := hAstep (n - 3) (by omega)
    have e : (n - 3) - 1 = n - 4 := by omega
    rw [e] at step2
    linarith
  have hB0 : P528486563902415208.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P528486563902415208.a] using h
  have hB1 : P528486563902415208.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P528486563902415208.a] using h
  have hB2 : P528486563902415208.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P528486563902415208.a] using h
  have hB3 : P528486563902415208.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 6, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P528486563902415208.a] using h
  have hBrec : ∀ n, 4 ≤ n → P528486563902415208.a n = P528486563902415208.a (n - 1) + P528486563902415208.a (n - 3) - P528486563902415208.a (n - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 6, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    simpa [P528486563902415208.a, h1, h2, h3] using h
  have hA0 : P10079712824075377381.a 0 = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have hA1 : P10079712824075377381.a 1 = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have hA2 : P10079712824075377381.a 2 = 6 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : P10079712824075377381.a 3 = 8 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hEq : ∀ n, P10079712824075377381.a n = P528486563902415208.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        rw [hArec n hn4, hBrec n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
  have hfinal := hEq n
  simpa [A047394] using hfinal

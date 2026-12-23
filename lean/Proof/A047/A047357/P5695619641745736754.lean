import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4` -/
theorem A047357.P5695619641745736754.correct : A047357.P5695619641745736754.Spec := by
  intro n
  show (P5695619641745736754.a n : ℤ) = P4875298562657142387.a n
  have hf0 : P5695619641745736754.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P5695619641745736754.f1] using h
  have hf1 : P5695619641745736754.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P5695619641745736754.f1] using h
  have hf2 : P5695619641745736754.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P5695619641745736754.f1] using h
  have hf3 : P5695619641745736754.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P5695619641745736754.f1] using h
  have hB0 : P4875298562657142387.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P4875298562657142387.a] using h
  have hB1 : P4875298562657142387.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P4875298562657142387.a] using h
  have hB2 : P4875298562657142387.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P4875298562657142387.a] using h
  have hB3 : P4875298562657142387.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P4875298562657142387.a] using h
  have hFrec : ∀ k, 4 ≤ k → P5695619641745736754.f1 k = SequenceMachineLib.digitalRoot (P5695619641745736754.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P5695619641745736754.f1, hlt] using h
  have hBrec : ∀ k, 4 ≤ k → P4875298562657142387.a k = P4875298562657142387.a (k - 1) + P4875298562657142387.a (k - 3) - P4875298562657142387.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P4875298562657142387.a, h1, h3, h4] using h
  have hFform : ∀ k, P5695619641745736754.f1 k = if k % 3 = 0 then (if k = 0 then 0 else 4) else if k % 3 = 1 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h0 : (k - 3) % 3 = 0
        · have hk0 : k % 3 = 0 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne]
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
  have hdr_id : ∀ k, SequenceMachineLib.digitalRoot (P5695619641745736754.f1 k : ℤ) = P5695619641745736754.f1 k := by
    intro k
    rw [hFform k]
    by_cases h0 : k % 3 = 0
    · by_cases hk0 : k = 0
      · simp [h0, hk0]
        norm_num [SequenceMachineLib.digitalRoot]
      · simp [h0, hk0]
        norm_num [SequenceMachineLib.digitalRoot]
    · by_cases h1 : k % 3 = 1
      · simp [h0, h1]
        norm_num [SequenceMachineLib.digitalRoot]
      · simp [h0, h1]
        norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P5695619641745736754.a n = ∑ j ∈ Finset.range (n + 1), P5695619641745736754.f1 j := by
    intro n
    simp [P5695619641745736754.a]
  have hAstep : ∀ n, 1 ≤ n → (P5695619641745736754.a n : ℤ) = (P5695619641745736754.a (n - 1) : ℤ) + (P5695619641745736754.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hA0 : (P5695619641745736754.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have hA1 : (P5695619641745736754.a 1 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have hA2 : (P5695619641745736754.a 2 : ℤ) = 3 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : (P5695619641745736754.a 3 : ℤ) = 7 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hnlt : n < 4
    · interval_cases n <;> simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hfn : P5695619641745736754.f1 n = P5695619641745736754.f1 (n - 3) := by
        rw [hFrec n hn4]
        exact hdr_id (n - 3)
      have hdiff : (P5695619641745736754.a (n - 3) : ℤ) - (P5695619641745736754.a (n - 4) : ℤ) = (P5695619641745736754.f1 (n - 3) : ℤ) := by
        have h := hAstep (n - 3) (by omega)
        have he : n - 3 - 1 = n - 4 := by omega
        rw [he] at h
        linarith
      rw [hBrec n hn4, hAstep n (by omega), ih1, hfn, ← ih3, ← ih4, ← hdiff]
      ring

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=4, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047311.P11517929337918905903.correct : A047311.P11517929337918905903.Spec := by
  intro n
  have hf0 : P11517929337918905903.f1 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℕ), 1, 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P11517929337918905903.f1] using h
  have hf1 : P11517929337918905903.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℕ), 1, 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P11517929337918905903.f1] using h
  have hf2 : P11517929337918905903.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℕ), 1, 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P11517929337918905903.f1] using h
  have hf3 : P11517929337918905903.f1 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℕ), 1, 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P11517929337918905903.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P11517929337918905903.f1 k = SequenceMachineLib.digitalRoot (P11517929337918905903.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(4 : ℕ), 1, 1, 5] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P11517929337918905903.f1, hlt] using h
  have hFform : ∀ k, P11517929337918905903.f1 k = if k = 0 then 4 else if k % 3 = 0 then 5 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        by_cases h1 : (k - 3) % 3 = 0
        · have hk1 : k % 3 = 0 := by omega
          simp [h1, hk1, hk0, hk30]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk1 : k % 3 ≠ 0 := by omega
          simp [h1, hk1, hk0, hk30]
          norm_num [SequenceMachineLib.digitalRoot]
  have hFper : ∀ k, 4 ≤ k → P11517929337918905903.f1 k = P11517929337918905903.f1 (k - 3) := by
    intro k hk
    rw [hFform k, hFform (k - 3)]
    have hk0 : k ≠ 0 := by omega
    have hk30 : k - 3 ≠ 0 := by omega
    by_cases h1 : (k - 3) % 3 = 0
    · have hk1 : k % 3 = 0 := by omega
      simp [h1, hk1, hk0, hk30]
    · have hk1 : k % 3 ≠ 0 := by omega
      simp [h1, hk1, hk0, hk30]
  have hA_apply : ∀ n, P11517929337918905903.a n = ∑ j ∈ Finset.range (n + 1), P11517929337918905903.f1 j := by
    intro n
    simp [P11517929337918905903.a]
  have hAstep : ∀ n, 1 ≤ n → (P11517929337918905903.a n : ℤ) = (P11517929337918905903.a (n - 1) : ℤ) + (P11517929337918905903.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hB0 : P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℤ), 5, 6, 11] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P14346593823484831739.a] using h
  have hB1 : P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℤ), 5, 6, 11] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P14346593823484831739.a] using h
  have hB2 : P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℤ), 5, 6, 11] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P14346593823484831739.a] using h
  have hB3 : P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt [(4 : ℤ), 5, 6, 11] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P14346593823484831739.a] using h
  have hBrec : ∀ k, 4 ≤ k → P14346593823484831739.a k = P14346593823484831739.a (k - 1) + P14346593823484831739.a (k - 3) - P14346593823484831739.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(4 : ℤ), 5, 6, 11] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P14346593823484831739.a, h1, h3, h4] using h
  have hRHS : ∀ n, A047311 (n + 1) = P14346593823484831739.a n := by
    intro n
    simp only [A047311, Nat.add_sub_cancel]
  have hA0 : (P11517929337918905903.a 0 : ℤ) = 4 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have hA1 : (P11517929337918905903.a 1 : ℤ) = 5 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have hA2 : (P11517929337918905903.a 2 : ℤ) = 6 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : (P11517929337918905903.a 3 : ℤ) = 11 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [hRHS] <;> simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
    · have hn4 : 4 ≤ n := by omega
      have ih1 : (P11517929337918905903.a (n - 1) : ℤ) = P14346593823484831739.a (n - 1) := by
        have h := ih (n - 1) (by omega)
        rwa [hRHS (n - 1)] at h
      have ih3 : (P11517929337918905903.a (n - 3) : ℤ) = P14346593823484831739.a (n - 3) := by
        have h := ih (n - 3) (by omega)
        rwa [hRHS (n - 3)] at h
      have ih4 : (P11517929337918905903.a (n - 4) : ℤ) = P14346593823484831739.a (n - 4) := by
        have h := ih (n - 4) (by omega)
        rwa [hRHS (n - 4)] at h
      have hstep := hAstep n (by omega)
      have hstep3 : (P11517929337918905903.a (n - 3) : ℤ) = (P11517929337918905903.a (n - 4) : ℤ) + (P11517929337918905903.f1 (n - 3) : ℤ) := by
        have h := hAstep (n - 3) (by omega)
        have he : n - 3 - 1 = n - 4 := by omega
        rwa [he] at h
      have hf_eq : (P11517929337918905903.f1 n : ℤ) = (P11517929337918905903.f1 (n - 3) : ℤ) := by
        rw [hFper n hn4]
      rw [hRHS n, hstep, ih1, hBrec n hn4, ← ih3, ← ih4, hstep3, hf_eq]
      ring

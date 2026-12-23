import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2, a(4)=2` -/
theorem A047294.P18292904832250868273.correct : A047294.P18292904832250868273.Spec := by
  intro n
  show (P18292904832250868273.a n : ℤ) = P7003508793639367296.a n
  have hf0 : P18292904832250868273.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P18292904832250868273.f1] using h
  have hf1 : P18292904832250868273.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P18292904832250868273.f1] using h
  have hf2 : P18292904832250868273.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P18292904832250868273.f1] using h
  have hf3 : P18292904832250868273.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P18292904832250868273.f1] using h
  have hf4 : P18292904832250868273.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P18292904832250868273.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P18292904832250868273.f1 k = SequenceMachineLib.digitalRoot (P18292904832250868273.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 2, 2, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P18292904832250868273.f1, hlt] using h
  have hFform : ∀ k, P18292904832250868273.f1 k = if k = 0 then 1 else if k % 4 = 1 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, ih']
        by_cases h0 : (k - 4) % 4 = 1
        · have hk0 : k % 4 = 1 := by omega
          have hk4ne : k - 4 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk4ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
        · have hk0 : k % 4 ≠ 1 := by omega
          have hk4ne : k - 4 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk4ne, hkne]
          norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : P7003508793639367296.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P7003508793639367296.a] using h
  have hb1 : P7003508793639367296.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P7003508793639367296.a] using h
  have hb2 : P7003508793639367296.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P7003508793639367296.a] using h
  have hb3 : P7003508793639367296.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P7003508793639367296.a] using h
  have hb4 : P7003508793639367296.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P7003508793639367296.a] using h
  have hBrec : ∀ k, 5 ≤ k → P7003508793639367296.a k = P7003508793639367296.a (k - 1) + P7003508793639367296.a (k - 4) - P7003508793639367296.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [P7003508793639367296.a, h1, h4, h5] using h
  have hA_apply : ∀ n, P18292904832250868273.a n = ∑ j ∈ Finset.range (n + 1), P18292904832250868273.f1 j := by
    intro n
    simp [P18292904832250868273.a]
  have hAstep : ∀ n, 1 ≤ n → (P18292904832250868273.a n : ℤ) = (P18292904832250868273.a (n - 1) : ℤ) + (P18292904832250868273.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
    · have hn5 : 5 ≤ n := by omega
      have ihn1 := ih (n - 1) (by omega)
      have ihn4 := ih (n - 4) (by omega)
      have ihn5 := ih (n - 5) (by omega)
      have hstep := hAstep n (by omega)
      have hnm : n - 4 - 1 = n - 5 := by omega
      have hstep4 := hAstep (n - 4) (by omega)
      rw [hnm] at hstep4
      have hf_eq : P18292904832250868273.f1 n = P18292904832250868273.f1 (n - 4) := by
        rw [hFform n, hFform (n - 4)]
        have hn0 : n ≠ 0 := by omega
        have hn40 : n - 4 ≠ 0 := by omega
        by_cases hmod : n % 4 = 1
        · have hmod4 : (n - 4) % 4 = 1 := by omega
          simp [hn0, hn40, hmod, hmod4]
        · have hmod4 : (n - 4) % 4 ≠ 1 := by omega
          simp [hn0, hn40, hmod, hmod4]
      have hf_eqz : (P18292904832250868273.f1 n : ℤ) = (P18292904832250868273.f1 (n - 4) : ℤ) := by
        exact_mod_cast hf_eq
      rw [hstep, ihn1, hBrec n hn5, ← ihn4, ← ihn5, hstep4, hf_eqz]
      ring

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=4` -/
theorem A047359.P11074851654837520935.correct : A047359.P11074851654837520935.Spec := by
  intro n
  show (P11074851654837520935.a n : ℤ) = P14873890226332443488.a n
  have hf0 : P11074851654837520935.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P11074851654837520935.f1] using h
  have hf1 : P11074851654837520935.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P11074851654837520935.f1] using h
  have hf2 : P11074851654837520935.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P11074851654837520935.f1] using h
  have hf3 : P11074851654837520935.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P11074851654837520935.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P11074851654837520935.f1 k = SequenceMachineLib.digitalRoot (P11074851654837520935.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P11074851654837520935.f1, hlt] using h
  have hFform : ∀ k, P11074851654837520935.f1 k = if k % 3 = 0 then (if k = 0 then 0 else 4) else if k % 3 = 1 then 2 else 1 := by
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
          simp [h0, hk0, hk3ne, hkne] <;> norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h1 : (k - 3) % 3 = 1
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 = 1 := by omega
            simp [h0, h1, hk0, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hFperiod : ∀ k, 4 ≤ k → P11074851654837520935.f1 k = P11074851654837520935.f1 (k - 3) := by
    intro k hk
    rw [hFform k, hFform (k - 3)]
    have hmod : k % 3 = (k - 3) % 3 := by omega
    have hkne : k ≠ 0 := by omega
    have hk3ne : k - 3 ≠ 0 := by omega
    rw [← hmod]
    simp [hkne, hk3ne]
  have hA_apply : ∀ n, P11074851654837520935.a n = ∑ j ∈ Finset.range (n + 1), P11074851654837520935.f1 j := by
    intro n
    simp [P11074851654837520935.a]
  have hAstep : ∀ n, 1 ≤ n → (P11074851654837520935.a n : ℤ) = (P11074851654837520935.a (n - 1) : ℤ) + (P11074851654837520935.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : P14873890226332443488.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P14873890226332443488.a] using h
  have hb1 : P14873890226332443488.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P14873890226332443488.a] using h
  have hb2 : P14873890226332443488.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P14873890226332443488.a] using h
  have hb3 : P14873890226332443488.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P14873890226332443488.a] using h
  have hbrec : ∀ k, 4 ≤ k → P14873890226332443488.a k = P14873890226332443488.a (k - 1) + P14873890226332443488.a (k - 3) - P14873890226332443488.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 3, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P14873890226332443488.a, h1, h3, h4] using h
  have ha0 : (P11074851654837520935.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha1 : (P11074851654837520935.a 1 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha2 : (P11074851654837520935.a 2 : ℤ) = 3 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha3 : (P11074851654837520935.a 3 : ℤ) = 7 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · have hn4 : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hstepn : (P11074851654837520935.a n : ℤ) = (P11074851654837520935.a (n - 1) : ℤ) + (P11074851654837520935.f1 n : ℤ) := hAstep n (by omega)
      have hstep3 : (P11074851654837520935.a (n - 3) : ℤ) = (P11074851654837520935.a (n - 4) : ℤ) + (P11074851654837520935.f1 (n - 3) : ℤ) := by
        have h := hAstep (n - 3) (by omega)
        have h34 : n - 3 - 1 = n - 4 := by omega
        rwa [h34] at h
      rw [hbrec n hn4, ← ih1, ← ih3, ← ih4, hstepn, hFperiod n hn4, hstep3]
      ring

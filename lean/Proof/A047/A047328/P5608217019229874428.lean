import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=1, a(4)=1` -/
theorem A047328.P5608217019229874428.correct : A047328.P5608217019229874428.Spec := by
  intro n
  show (P5608217019229874428.a n : ℤ) = A047328.P9193013736749707495.a n
  have hf0 : P5608217019229874428.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P5608217019229874428.f1] using h
  have hf1 : P5608217019229874428.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P5608217019229874428.f1] using h
  have hf2 : P5608217019229874428.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P5608217019229874428.f1] using h
  have hf3 : P5608217019229874428.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P5608217019229874428.f1] using h
  have hf4 : P5608217019229874428.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P5608217019229874428.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P5608217019229874428.f1 k = SequenceMachineLib.digitalRoot (P5608217019229874428.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 2, 1, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P5608217019229874428.f1, hlt] using h
  have hFform : ∀ k, P5608217019229874428.f1 k = if k = 0 then 0 else if k % 4 = 1 then 3 else if k % 4 = 2 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, ih']
        by_cases h1 : k % 4 = 1
        · have hm1 : (k - 4) % 4 = 1 := by omega
          have hkne : k ≠ 0 := by omega
          have hmne : k - 4 ≠ 0 := by omega
          simp [h1, hm1, hkne, hmne]
          norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h2 : k % 4 = 2
          · have hm2 : (k - 4) % 4 = 2 := by omega
            have hkne : k ≠ 0 := by omega
            have hmne : k - 4 ≠ 0 := by omega
            simp [h1, h2, hm2, hkne, hmne]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hm1 : (k - 4) % 4 ≠ 1 := by omega
            have hm2 : (k - 4) % 4 ≠ 2 := by omega
            have hkne : k ≠ 0 := by omega
            have hmne : k - 4 ≠ 0 := by omega
            simp [h1, h2, hm1, hm2, hkne, hmne]
            norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P5608217019229874428.a n = ∑ j ∈ Finset.range (n + 1), P5608217019229874428.f1 j := by
    intro n
    simp [P5608217019229874428.a]
  have hAstep : ∀ n, 1 ≤ n → (P5608217019229874428.a n : ℤ) = (P5608217019229874428.a (n - 1) : ℤ) + (P5608217019229874428.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : A047328.P9193013736749707495.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb1 : A047328.P9193013736749707495.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb2 : A047328.P9193013736749707495.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb3 : A047328.P9193013736749707495.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb4 : A047328.P9193013736749707495.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hbrec : ∀ k, 5 ≤ k → A047328.P9193013736749707495.a k = A047328.P9193013736749707495.a (k - 1) + A047328.P9193013736749707495.a (k - 4) - A047328.P9193013736749707495.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047328.P9193013736749707495.a, h1, h4, h5] using h
  have hmain : ∀ n, (P5608217019229874428.a n : ℤ) = A047328.P9193013736749707495.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hA_n := hAstep n (by omega)
        have hdiff : (P5608217019229874428.a (n - 4) : ℤ) - (P5608217019229874428.a (n - 5) : ℤ) = (P5608217019229874428.f1 (n - 4) : ℤ) := by
          have h := hAstep (n - 4) (by omega)
          have heq : n - 4 - 1 = n - 5 := by omega
          rw [heq] at h
          linarith
        have hf_eq : P5608217019229874428.f1 n = P5608217019229874428.f1 (n - 4) := by
          have hmod : (n - 4) % 4 = n % 4 := by omega
          have hkne : n ≠ 0 := by omega
          have hmne : n - 4 ≠ 0 := by omega
          rw [hFform n, hFform (n - 4), hmod]
          simp [hkne, hmne]
        have hf_cast : (P5608217019229874428.f1 n : ℤ) = (P5608217019229874428.f1 (n - 4) : ℤ) := by rw [hf_eq]
        have hbr := hbrec n hn5
        linarith [hA_n, ih1, ih4, ih5, hbr, hdiff, hf_cast]
  exact hmain n

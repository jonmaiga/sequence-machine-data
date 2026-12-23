import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=1` -/
theorem A047271.P17488452202492971859.correct : A047271.P17488452202492971859.Spec := by
  intro n
  show (P17488452202492971859.a n : ℤ) = P4758711387469422698.a n
  have hf0 : P17488452202492971859.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P17488452202492971859.f1] using h
  have hf1 : P17488452202492971859.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P17488452202492971859.f1] using h
  have hf2 : P17488452202492971859.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P17488452202492971859.f1] using h
  have hf3 : P17488452202492971859.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 3, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P17488452202492971859.f1] using h
  have hb0 : P4758711387469422698.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 0) (by decide)
    simpa [P4758711387469422698.a] using h
  have hb1 : P4758711387469422698.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 1) (by decide)
    simpa [P4758711387469422698.a] using h
  have hb2 : P4758711387469422698.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 2) (by decide)
    simpa [P4758711387469422698.a] using h
  have hb3 : P4758711387469422698.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 5, 6] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 3) (by decide)
    simpa [P4758711387469422698.a] using h
  have hFrec : ∀ k, 4 ≤ k → P17488452202492971859.f1 k = SequenceMachineLib.digitalRoot (P17488452202492971859.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 3, 2, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P17488452202492971859.f1, hlt] using h
  have hbrec : ∀ k, 4 ≤ k → P4758711387469422698.a k = P4758711387469422698.a (k - 1) + P4758711387469422698.a (k - 3) - P4758711387469422698.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 5, 6] (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P4758711387469422698.a, h1, h3, h4] using h
  have hFform : ∀ k, P17488452202492971859.f1 k = if k % 3 = 0 then (if k = 0 then 0 else 1) else if k % 3 = 1 then 3 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        have hk3ne : k - 3 ≠ 0 := by omega
        by_cases h0 : (k - 3) % 3 = 0
        · have hk0 : k % 3 = 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne] <;> norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h1 : (k - 3) % 3 = 1
          · have hk1 : k % 3 = 1 := by omega
            have hk0 : k % 3 ≠ 0 := by omega
            simp [h0, h1, hk0, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P17488452202492971859.a n = ∑ j ∈ Finset.range (n + 1), P17488452202492971859.f1 j := by
    intro n
    simp [P17488452202492971859.a]
  have hAstep : ∀ n, 1 ≤ n → (P17488452202492971859.a n : ℤ) = (P17488452202492971859.a (n - 1) : ℤ) + (P17488452202492971859.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hAform : ∀ n, (P17488452202492971859.a n : ℤ) = 2 * (n : ℤ) + (if n % 3 = 0 then 0 else 1) := by
    intro n
    induction n with
    | zero =>
      norm_num [hA_apply, Finset.sum_range_succ, hf0]
    | succ n ih =>
      have hstep : (P17488452202492971859.a (n + 1) : ℤ) = (P17488452202492971859.a n : ℤ) + (P17488452202492971859.f1 (n + 1) : ℤ) := by
        have h := hAstep (n + 1) (by omega)
        simpa using h
      rw [hstep, ih, hFform (n + 1)]
      by_cases h0 : (n + 1) % 3 = 0
      · have hne : n + 1 ≠ 0 := by omega
        have hn0 : n % 3 ≠ 0 := by omega
        simp [h0, hn0, hne] <;> push_cast <;> ring
      · by_cases h1 : (n + 1) % 3 = 1
        · have hn0 : n % 3 = 0 := by omega
          simp [h0, h1, hn0] <;> push_cast <;> ring
        · have hn0 : n % 3 ≠ 0 := by omega
          simp [h0, h1, hn0] <;> push_cast <;> ring
  have hBform : ∀ m, P4758711387469422698.a m = 2 * (m : ℤ) + (if m % 3 = 0 then 0 else 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have c1 : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m by omega)]
          simp
        have c3 : (((m - 3 : ℕ) : ℤ)) = (m : ℤ) - 3 := by
          rw [Nat.cast_sub (show 3 ≤ m by omega)]
          simp
        have c4 : (((m - 4 : ℕ) : ℤ)) = (m : ℤ) - 4 := by
          rw [Nat.cast_sub (show 4 ≤ m by omega)]
          simp
        rw [hbrec m hm4, ih1, ih3, ih4, c1, c3, c4]
        by_cases h0 : m % 3 = 0
        · have e1 : (m - 1) % 3 ≠ 0 := by omega
          have e3 : (m - 3) % 3 = 0 := by omega
          have e4 : (m - 4) % 3 ≠ 0 := by omega
          simp [h0, e1, e3, e4] <;> ring
        · by_cases h1 : m % 3 = 1
          · have e1 : (m - 1) % 3 = 0 := by omega
            have e3 : (m - 3) % 3 ≠ 0 := by omega
            have e4 : (m - 4) % 3 = 0 := by omega
            simp [h0, h1, e1, e3, e4] <;> ring
          · have e1 : (m - 1) % 3 ≠ 0 := by omega
            have e3 : (m - 3) % 3 ≠ 0 := by omega
            have e4 : (m - 4) % 3 ≠ 0 := by omega
            simp [h0, h1, e1, e3, e4] <;> ring
  rw [hAform n, hBform n]

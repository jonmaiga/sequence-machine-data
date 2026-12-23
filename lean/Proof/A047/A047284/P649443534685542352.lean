import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047284.P649443534685542352.correct : A047284.P649443534685542352.Spec := by
  intro n
  show (P649443534685542352.a n : ℤ) = P9390719853575627462.a n
  have hf0 : P649443534685542352.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P649443534685542352.f1] using h
  have hf1 : P649443534685542352.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P649443534685542352.f1] using h
  have hf2 : P649443534685542352.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P649443534685542352.f1] using h
  have hf3 : P649443534685542352.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P649443534685542352.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P649443534685542352.f1 k = SequenceMachineLib.digitalRoot (P649443534685542352.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P649443534685542352.f1, hlt] using h
  have hFform : ∀ k, P649443534685542352.f1 k = if k % 3 = 0 then (if k = 0 then 2 else 3) else if k % 3 = 1 then 1 else 3 := by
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
          · have hk1 : k % 3 = 1 := by omega
            have hk0 : k % 3 ≠ 0 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 3 ≠ 0 := by omega
            have hk1 : k % 3 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P9390719853575627462.a] using h
  have hb1 : P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P9390719853575627462.a] using h
  have hb2 : P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P9390719853575627462.a] using h
  have hb3 : P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P9390719853575627462.a] using h
  have hBrec : ∀ k, 4 ≤ k → P9390719853575627462.a k = P9390719853575627462.a (k - 1) + P9390719853575627462.a (k - 3) - P9390719853575627462.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have hlt1 : k - 1 < k := by omega
    have hlt3 : k - 3 < k := by omega
    have hlt4 : k - 4 < k := by omega
    simpa [P9390719853575627462.a, hlt1, hlt3, hlt4] using h
  have hBform : ∀ m, P9390719853575627462.a m = 7 * ((m / 3 : ℕ) : ℤ) + (if m % 3 = 0 then 2 else if m % 3 = 1 then 3 else 6) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        rw [hBrec m hm4, ih1, ih3, ih4]
        by_cases h0 : m % 3 = 0
        · have hmod1 : (m - 1) % 3 = 2 := by omega
          have hmod3 : (m - 3) % 3 = 0 := by omega
          have hmod4 : (m - 4) % 3 = 2 := by omega
          simp [h0, hmod1, hmod3, hmod4] <;> omega
        · by_cases h1 : m % 3 = 1
          · have hmod1 : (m - 1) % 3 = 0 := by omega
            have hmod3 : (m - 3) % 3 = 1 := by omega
            have hmod4 : (m - 4) % 3 = 0 := by omega
            simp [h0, h1, hmod1, hmod3, hmod4] <;> omega
          · have hmod1 : (m - 1) % 3 = 1 := by omega
            have hmod3 : (m - 3) % 3 = 2 := by omega
            have hmod4 : (m - 4) % 3 = 1 := by omega
            simp [h0, h1, hmod1, hmod3, hmod4] <;> omega
  have hA_apply : ∀ n, P649443534685542352.a n = ∑ j ∈ Finset.range (n + 1), P649443534685542352.f1 j := by
    intro n
    simp [P649443534685542352.a]
  have hAstep : ∀ n, 1 ≤ n → (P649443534685542352.a n : ℤ) = (P649443534685542352.a (n - 1) : ℤ) + (P649443534685542352.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hA0 : (P649443534685542352.a 0 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have hAform : ∀ n, (P649443534685542352.a n : ℤ) = 7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 0 then 2 else if n % 3 = 1 then 3 else 6) := by
    intro n
    induction n with
    | zero =>
      rw [hA0]
      norm_num
    | succ n ih =>
      have hstep : (P649443534685542352.a (n + 1) : ℤ) = (P649443534685542352.a n : ℤ) + (P649443534685542352.f1 (n + 1) : ℤ) := by
        have h := hAstep (n + 1) (by omega)
        simpa using h
      rw [hstep, ih, hFform (n + 1)]
      by_cases h0 : (n + 1) % 3 = 0
      · have hne : n + 1 ≠ 0 := by omega
        have hn0 : n % 3 ≠ 0 := by omega
        have hn1 : n % 3 ≠ 1 := by omega
        simp [h0, hne, hn0, hn1] <;> omega
      · by_cases h1 : (n + 1) % 3 = 1
        · have hn0m : n % 3 = 0 := by omega
          simp [h0, h1, hn0m] <;> omega
        · have hn1m : n % 3 = 1 := by omega
          have hn0 : n % 3 ≠ 0 := by omega
          simp [h0, h1, hn1m, hn0] <;> omega
  rw [hAform n, hBform n]

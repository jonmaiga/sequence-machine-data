import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=2` -/
theorem A047386.P1026437093637437842.correct : A047386.P1026437093637437842.Spec := by
  intro n
  show (P1026437093637437842.a n : ℤ) = P2577178386288031813.a n
  have hf0 : P1026437093637437842.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P1026437093637437842.f1] using h
  have hf1 : P1026437093637437842.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P1026437093637437842.f1] using h
  have hf2 : P1026437093637437842.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P1026437093637437842.f1] using h
  have hf3 : P1026437093637437842.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P1026437093637437842.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P1026437093637437842.f1 k = SequenceMachineLib.digitalRoot (P1026437093637437842.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P1026437093637437842.f1, hlt] using h
  have hFform : ∀ k, P1026437093637437842.f1 k = if k % 3 = 2 then 3 else if k = 0 then 0 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        by_cases h0 : (k - 3) % 3 = 2
        · have hk0 : k % 3 = 2 := by omega
          simp [h0, hk0] <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hk0 : k % 3 ≠ 2 := by omega
          have hk3ne : k - 3 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [h0, hk0, hk3ne, hkne] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : P2577178386288031813.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P2577178386288031813.a] using h
  have hb1 : P2577178386288031813.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P2577178386288031813.a] using h
  have hb2 : P2577178386288031813.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P2577178386288031813.a] using h
  have hb3 : P2577178386288031813.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P2577178386288031813.a] using h
  have hBrec : ∀ k, 4 ≤ k → P2577178386288031813.a k = P2577178386288031813.a (k - 1) + P2577178386288031813.a (k - 3) - P2577178386288031813.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 5, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P2577178386288031813.a, h1, h3, h4] using h
  have hBform : ∀ m : ℕ, P2577178386288031813.a m = 7 * ((m / 3 : ℕ) : ℤ) + (if m % 3 = 1 then 2 else if m % 3 = 2 then 5 else 0) := by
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
        by_cases hr0 : m % 3 = 0
        · have h1 : (m - 1) % 3 = 2 := by omega
          have h3 : (m - 3) % 3 = 0 := by omega
          have h4 : (m - 4) % 3 = 2 := by omega
          simp [hr0, h1, h3, h4] <;> omega
        · by_cases hr1 : m % 3 = 1
          · have h1 : (m - 1) % 3 = 0 := by omega
            have h3 : (m - 3) % 3 = 1 := by omega
            have h4 : (m - 4) % 3 = 0 := by omega
            simp [hr0, hr1, h1, h3, h4] <;> omega
          · have hr2 : m % 3 = 2 := by omega
            have h1 : (m - 1) % 3 = 1 := by omega
            have h3 : (m - 3) % 3 = 2 := by omega
            have h4 : (m - 4) % 3 = 1 := by omega
            simp [hr0, hr1, hr2, h1, h3, h4] <;> omega
  have hA_apply : ∀ n, P1026437093637437842.a n = ∑ j ∈ Finset.range (n + 1), P1026437093637437842.f1 j := by
    intro n
    simp [P1026437093637437842.a]
  have hAstep : ∀ n, 1 ≤ n → (P1026437093637437842.a n : ℤ) = (P1026437093637437842.a (n - 1) : ℤ) + (P1026437093637437842.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hA0 : (P1026437093637437842.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  induction n with
  | zero =>
    rw [hA0, hBform 0]
    norm_num
  | succ n ih =>
    have hstep : (P1026437093637437842.a (n + 1) : ℤ) = (P1026437093637437842.a n : ℤ) + (P1026437093637437842.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    rw [hstep, ih, hBform (n + 1), hBform n, hFform (n + 1)]
    by_cases h2 : (n + 1) % 3 = 2
    · have hn : n % 3 = 1 := by omega
      have hne : n + 1 ≠ 0 := by omega
      simp [h2, hn, hne] <;> omega
    · by_cases h1 : (n + 1) % 3 = 1
      · have hn : n % 3 = 0 := by omega
        have hne : n + 1 ≠ 0 := by omega
        simp [h2, h1, hn, hne] <;> omega
      · have h0 : (n + 1) % 3 = 0 := by omega
        have hn : n % 3 = 2 := by omega
        have hne : n + 1 ≠ 0 := by omega
        simp [h2, h1, h0, hn, hne] <;> omega

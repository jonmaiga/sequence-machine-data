import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=2` -/
theorem A047259.P12329260959644920133.correct : A047259.P12329260959644920133.Spec := by
  have hf0 : P12329260959644920133.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 3, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P12329260959644920133.f1] using h
  have hf1 : P12329260959644920133.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 3, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P12329260959644920133.f1] using h
  have hf2 : P12329260959644920133.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 3, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P12329260959644920133.f1] using h
  have hf3 : P12329260959644920133.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 3, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P12329260959644920133.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P12329260959644920133.f1 k = SequenceMachineLib.digitalRoot (P12329260959644920133.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 3, 1, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P12329260959644920133.f1, hlt] using h
  have hFform : ∀ k, P12329260959644920133.f1 k = if k = 0 then 1 else if k % 3 = 1 then 3 else if k % 3 = 2 then 1 else 2 := by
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
        by_cases h1 : k % 3 = 1
        · have h1' : (k - 3) % 3 = 1 := by omega
          simp [hk0, h1, hk30, h1'] <;> norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h2 : k % 3 = 2
          · have h2' : (k - 3) % 3 = 2 := by omega
            simp [hk0, h1, h2, hk30, h1, h2'] <;> norm_num [SequenceMachineLib.digitalRoot]
          · have h0 : k % 3 = 0 := by omega
            have h1' : (k - 3) % 3 ≠ 1 := by omega
            have h2' : (k - 3) % 3 ≠ 2 := by omega
            simp [hk0, h1, h2, hk30, h1', h2'] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P12329260959644920133.a n = ∑ j ∈ Finset.range (n + 1), P12329260959644920133.f1 j := by
    intro n
    simp [P12329260959644920133.a]
  have hAstep : ∀ n, 1 ≤ n → (P12329260959644920133.a n : ℤ) = (P12329260959644920133.a (n - 1) : ℤ) + (P12329260959644920133.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hSum3 : ∀ n, 3 ≤ n → (P12329260959644920133.f1 (n - 2) : ℤ) + (P12329260959644920133.f1 (n - 1) : ℤ) + (P12329260959644920133.f1 n : ℤ) = 6 := by
    intro n hn
    rw [hFform (n - 2), hFform (n - 1), hFform n]
    have hn0 : n ≠ 0 := by omega
    have hn10 : n - 1 ≠ 0 := by omega
    have hn20 : n - 2 ≠ 0 := by omega
    have hmodcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmodcases with h | h | h
    · have e1 : (n - 1) % 3 = 2 := by omega
      have e2 : (n - 2) % 3 = 1 := by omega
      simp [hn0, hn10, hn20, h, e1, e2] <;> norm_num
    · have e1 : (n - 1) % 3 = 0 := by omega
      have e2 : (n - 2) % 3 = 2 := by omega
      simp [hn0, hn10, hn20, h, e1, e2] <;> norm_num
    · have e1 : (n - 1) % 3 = 1 := by omega
      have e2 : (n - 2) % 3 = 0 := by omega
      simp [hn0, hn10, hn20, h, e1, e2] <;> norm_num
  have hb0 : A047259.P9768234234403488961.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 4, 5] (fun n a => a (n - 3) + 6) (n := 0) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb1 : A047259.P9768234234403488961.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 4, 5] (fun n a => a (n - 3) + 6) (n := 1) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hb2 : A047259.P9768234234403488961.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 4, 5] (fun n a => a (n - 3) + 6) (n := 2) (by decide)
    simpa [A047259.P9768234234403488961.a] using h
  have hBrec : ∀ k, 3 ≤ k → A047259.P9768234234403488961.a k = A047259.P9768234234403488961.a (k - 3) + 6 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 4, 5] (fun n a => a (n - 3) + 6) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [A047259.P9768234234403488961.a, hlt] using h
  have hmain : ∀ n, (P12329260959644920133.a n : ℤ) = (A047259.P9768234234403488961.a n : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hb0, hb1, hb2]
      · have hk3 : 3 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        have hbrecZ : (A047259.P9768234234403488961.a k : ℤ) = (A047259.P9768234234403488961.a (k - 3) : ℤ) + 6 := by
          exact_mod_cast hBrec k hk3
        have hsum := hSum3 k hk3
        have s1 := hAstep k (by omega)
        have s2 := hAstep (k - 1) (by omega)
        have s3 := hAstep (k - 2) (by omega)
        have e2 : k - 1 - 1 = k - 2 := by omega
        have e3 : k - 2 - 1 = k - 3 := by omega
        rw [e2] at s2
        rw [e3] at s3
        linarith
  intro n
  rw [hmain n]
  simp [A047259]

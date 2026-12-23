import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4` -/
theorem A047350.P6683898209395779430.correct : A047350.P6683898209395779430.Spec := by
  intro n
  have hb0 : P10128043703620444739.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 4] (fun n a => a (n - 3) + 7) (n := 0) (by decide)
    simpa [P10128043703620444739.a] using h
  have hb1 : P10128043703620444739.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 4] (fun n a => a (n - 3) + 7) (n := 1) (by decide)
    simpa [P10128043703620444739.a] using h
  have hb2 : P10128043703620444739.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 2, 4] (fun n a => a (n - 3) + 7) (n := 2) (by decide)
    simpa [P10128043703620444739.a] using h
  have hBrec : ∀ k, 3 ≤ k → P10128043703620444739.a k = P10128043703620444739.a (k - 3) + 7 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 2, 4] (fun n a => a (n - 3) + 7) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P10128043703620444739.a, hlt] using h
  have hf0 : P6683898209395779430.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P6683898209395779430.f1] using h
  have hf1 : P6683898209395779430.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P6683898209395779430.f1] using h
  have hf2 : P6683898209395779430.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P6683898209395779430.f1] using h
  have hf3 : P6683898209395779430.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P6683898209395779430.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P6683898209395779430.f1 k = SequenceMachineLib.digitalRoot (P6683898209395779430.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 2, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P6683898209395779430.f1, hlt] using h
  have hFform : ∀ k, P6683898209395779430.f1 k = if k = 0 then 1 else if k % 3 = 0 then 4 else if k % 3 = 1 then 1 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, ih']
        have hne : k - 3 ≠ 0 := by omega
        have hkne : k ≠ 0 := by omega
        by_cases h1 : (k - 3) % 3 = 0
        · have hk1 : k % 3 = 0 := by omega
          have hk1ne : k % 3 ≠ 1 := by omega
          have h0ne : (k - 3) % 3 ≠ 1 := by omega
          simp [hne, hkne, h1, hk1, hk1ne, h0ne] <;> norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h2 : (k - 3) % 3 = 1
          · have hk1 : k % 3 = 1 := by omega
            have hk0 : k % 3 ≠ 0 := by omega
            simp [hne, hkne, h1, h2, hk1, hk0] <;> norm_num [SequenceMachineLib.digitalRoot]
          · have hk2 : k % 3 = 2 := by omega
            simp [hne, hkne, h1, h2, hk2] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hBformNat : ∀ m, P10128043703620444739.a m = (if m % 3 = 0 then 1 else if m % 3 = 1 then 2 else 4) + 7 * (m / 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> simp [hb0, hb1, hb2]
      · have hm3 : 3 ≤ m := by omega
        have ih' := ih (m - 3) (by omega)
        rw [hBrec m hm3, ih']
        have hmod : (m - 3) % 3 = m % 3 := by omega
        have hdiv : m / 3 = (m - 3) / 3 + 1 := by omega
        rw [hmod, hdiv]
        ring
  have hA_apply : ∀ n, P6683898209395779430.a n = ∑ j ∈ Finset.range (n + 1), P6683898209395779430.f1 j := by
    intro n
    simp [P6683898209395779430.a]
  have hAstep : ∀ n, 1 ≤ n → (P6683898209395779430.a n : ℤ) = (P6683898209395779430.a (n - 1) : ℤ) + (P6683898209395779430.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hBapply : ∀ m, A047350 (m + 1) = (P10128043703620444739.a m : ℤ) := by
    intro m
    simp [A047350]
  have hA0n : P6683898209395779430.a 0 = 1 := by
    simp [hA_apply 0, hf0]
  induction n with
  | zero =>
    simp [hBapply 0, hb0, hA0n]
  | succ n ih =>
    have hstep : (P6683898209395779430.a (n + 1) : ℤ) = (P6683898209395779430.a n : ℤ) + (P6683898209395779430.f1 (n + 1) : ℤ) := by
      have h := hAstep (n + 1) (by omega)
      simpa using h
    have ihn : (P6683898209395779430.a n : ℤ) = (P10128043703620444739.a n : ℤ) := by
      rw [ih, hBapply n]
    rw [hstep, ihn, hBapply (n + 1), hBformNat (n + 1), hBformNat n, hFform (n + 1)]
    by_cases h0 : (n + 1) % 3 = 0
    · have hnmod : n % 3 = 2 := by omega
      have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
      have hne : n + 1 ≠ 0 := by omega
      simp [h0, hnmod, hdiv, hne] <;> push_cast <;> ring
    · by_cases h1 : (n + 1) % 3 = 1
      · have hnmod : n % 3 = 0 := by omega
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        have hne : n + 1 ≠ 0 := by omega
        simp [h0, h1, hnmod, hdiv, hne] <;> push_cast <;> ring
      · have hnmod : n % 3 = 1 := by omega
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        have hne : n + 1 ≠ 0 := by omega
        simp [h0, h1, hnmod, hdiv, hne] <;> push_cast <;> ring

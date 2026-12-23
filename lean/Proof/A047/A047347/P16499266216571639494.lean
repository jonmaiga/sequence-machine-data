import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047347.P16499266216571639494.correct : A047347.P16499266216571639494.Spec := by
  intro n
  have hf0 : P16499266216571639494.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P16499266216571639494.f1] using h
  have hf1 : P16499266216571639494.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P16499266216571639494.f1] using h
  have hf2 : P16499266216571639494.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P16499266216571639494.f1] using h
  have hf3 : P16499266216571639494.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P16499266216571639494.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P16499266216571639494.f1 k = SequenceMachineLib.digitalRoot (P16499266216571639494.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 3, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P16499266216571639494.f1, hlt] using h
  have hFform : ∀ k, P16499266216571639494.f1 k = if k = 0 then 0 else if k % 3 = 1 then 1 else 3 := by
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
        by_cases h1 : (k - 3) % 3 = 1
        · have hk1 : k % 3 = 1 := by omega
          simp [hk0, hk30, h1, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
        · have hk1 : k % 3 ≠ 1 := by omega
          simp [hk0, hk30, h1, hk1] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hf_period : ∀ k, 4 ≤ k → P16499266216571639494.f1 k = P16499266216571639494.f1 (k - 3) := by
    intro k hk
    rw [hFform k, hFform (k - 3)]
    have hk0 : k ≠ 0 := by omega
    have hk30 : k - 3 ≠ 0 := by omega
    by_cases h1 : k % 3 = 1
    · have h2 : (k - 3) % 3 = 1 := by omega
      simp [hk0, hk30, h1, h2]
    · have h2 : (k - 3) % 3 ≠ 1 := by omega
      simp [hk0, hk30, h1, h2]
  have hB0 : A047347.P7840429224213069562.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB1 : A047347.P7840429224213069562.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB2 : A047347.P7840429224213069562.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB3 : A047347.P7840429224213069562.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047347.P7840429224213069562.a k = A047347.P7840429224213069562.a (k - 1) + A047347.P7840429224213069562.a (k - 3) - A047347.P7840429224213069562.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 4, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    simpa [A047347.P7840429224213069562.a, h1, h2, h3] using h
  have hA_apply : ∀ m, P16499266216571639494.a m = ∑ j ∈ Finset.range (m + 1), P16499266216571639494.f1 j := by
    intro m
    simp [P16499266216571639494.a]
  have hAstep : ∀ m, 1 ≤ m → (P16499266216571639494.a m : ℤ) = (P16499266216571639494.a (m - 1) : ℤ) + (P16499266216571639494.f1 m : ℤ) := by
    intro m hm
    rw [hA_apply m, hA_apply (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Finset.sum_range_succ]
    push_cast
    ring
  have hA0 : (P16499266216571639494.a 0 : ℤ) = 0 := by
    simp [hA_apply, Finset.sum_range_succ, hf0]
  have hA1 : (P16499266216571639494.a 1 : ℤ) = 1 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have hA2 : (P16499266216571639494.a 2 : ℤ) = 4 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : (P16499266216571639494.a 3 : ℤ) = 7 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hmain : ∀ m, (P16499266216571639494.a m : ℤ) = A047347.P7840429224213069562.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hA0, hB0]
        · rw [hA1, hB1]
        · rw [hA2, hB2]
        · rw [hA3, hB3]
      · have hm4 : 4 ≤ m := by omega
        have hsub : m - 3 - 1 = m - 4 := by omega
        rw [hAstep m (by omega), hBrec m hm4, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega), ← ih (m - 4) (by omega), hAstep (m - 3) (by omega), hsub, hf_period m hm4]
        ring
  simpa [A047347] using hmain n

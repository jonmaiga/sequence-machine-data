import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3` -/
theorem A047372.P243020554830402758.correct : A047372.P243020554830402758.Spec := by
  intro n
  show (P243020554830402758.a n : ℤ) = P3641374813680755785.a n
  have hf0 : P243020554830402758.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P243020554830402758.f1] using h
  have hf1 : P243020554830402758.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P243020554830402758.f1] using h
  have hf2 : P243020554830402758.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P243020554830402758.f1] using h
  have hf3 : P243020554830402758.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P243020554830402758.f1] using h
  have hf4 : P243020554830402758.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P243020554830402758.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P243020554830402758.f1 k = SequenceMachineLib.digitalRoot (P243020554830402758.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P243020554830402758.f1, hlt] using h
  have hA_apply : ∀ n, P243020554830402758.a n = ∑ j ∈ Finset.range (n + 1), P243020554830402758.f1 j := by
    intro n
    simp [P243020554830402758.a]
  have hAstep : ∀ n, 1 ≤ n → (P243020554830402758.a n : ℤ) = (P243020554830402758.a (n - 1) : ℤ) + (P243020554830402758.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hFmem : ∀ k, P243020554830402758.f1 k = 1 ∨ P243020554830402758.f1 k = 2 ∨ P243020554830402758.f1 k = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        rw [hFrec k hk5]
        rcases ih (k - 4) (by omega) with h | h | h <;> rw [h] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hDR : ∀ k, SequenceMachineLib.digitalRoot (P243020554830402758.f1 k : ℤ) = P243020554830402758.f1 k := by
    intro k
    rcases hFmem k with h | h | h <;> rw [h] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hA0 : (P243020554830402758.a 0 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have hA1 : (P243020554830402758.a 1 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have hA2 : (P243020554830402758.a 2 : ℤ) = 3 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : (P243020554830402758.a 3 : ℤ) = 5 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hA4 : (P243020554830402758.a 4 : ℤ) = 8 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hb0 : P3641374813680755785.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P3641374813680755785.a] using h
  have hb1 : P3641374813680755785.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P3641374813680755785.a] using h
  have hb2 : P3641374813680755785.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P3641374813680755785.a] using h
  have hb3 : P3641374813680755785.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P3641374813680755785.a] using h
  have hb4 : P3641374813680755785.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P3641374813680755785.a] using h
  have hBrec : ∀ k, 5 ≤ k → P3641374813680755785.a k = P3641374813680755785.a (k - 1) + P3641374813680755785.a (k - 4) - P3641374813680755785.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 3, 5, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [P3641374813680755785.a, h1, h4, h5] using h
  have key : ∀ m, (P243020554830402758.a m : ℤ) = P3641374813680755785.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> simp [hA0, hA1, hA2, hA3, hA4, hb0, hb1, hb2, hb3, hb4]
      · have hm5 : 5 ≤ m := by omega
        have hstep : (P243020554830402758.a m : ℤ) = (P243020554830402758.a (m - 1) : ℤ) + (P243020554830402758.f1 m : ℤ) := hAstep m (by omega)
        have hFn : P243020554830402758.f1 m = P243020554830402758.f1 (m - 4) := by
          rw [hFrec m hm5]
          exact hDR (m - 4)
        have hFnZ : (P243020554830402758.f1 m : ℤ) = (P243020554830402758.f1 (m - 4) : ℤ) := by exact_mod_cast hFn
        have hstep4 : (P243020554830402758.a (m - 4) : ℤ) = (P243020554830402758.a (m - 5) : ℤ) + (P243020554830402758.f1 (m - 4) : ℤ) := by
          have h := hAstep (m - 4) (by omega)
          have e : m - 4 - 1 = m - 5 := by omega
          rw [e] at h
          exact h
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have hbrecm := hBrec m hm5
        linarith
  exact key n

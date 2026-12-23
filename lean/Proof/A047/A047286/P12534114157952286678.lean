import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047286.P12534114157952286678.correct : A047286.P12534114157952286678.Spec := by
  intro n
  have hf0 : P12534114157952286678.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P12534114157952286678.f1] using h
  have hf1 : P12534114157952286678.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P12534114157952286678.f1] using h
  have hf2 : P12534114157952286678.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P12534114157952286678.f1] using h
  have hf3 : P12534114157952286678.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P12534114157952286678.f1] using h
  have hf4 : P12534114157952286678.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P12534114157952286678.f1] using h
  have hb0 : P1797588909138045173.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P1797588909138045173.a] using h
  have hb1 : P1797588909138045173.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P1797588909138045173.a] using h
  have hb2 : P1797588909138045173.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P1797588909138045173.a] using h
  have hb3 : P1797588909138045173.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P1797588909138045173.a] using h
  have hb4 : P1797588909138045173.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P1797588909138045173.a] using h
  have hFrec : ∀ k, 5 ≤ k → P12534114157952286678.f1 k = SequenceMachineLib.digitalRoot (P12534114157952286678.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P12534114157952286678.f1, hlt] using h
  have hBrec : ∀ k, 5 ≤ k → P1797588909138045173.a k = P1797588909138045173.a (k - 1) + P1797588909138045173.a (k - 4) - P1797588909138045173.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have hlt1 : k - 1 < k := by omega
    have hlt4 : k - 4 < k := by omega
    have hlt5 : k - 5 < k := by omega
    simpa [P1797588909138045173.a, hlt1, hlt4, hlt5] using h
  have hdr : ∀ x : ℕ, x = 1 ∨ x = 2 ∨ x = 3 → SequenceMachineLib.digitalRoot (x : ℤ) = x := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> norm_num [SequenceMachineLib.digitalRoot]
  have hFval : ∀ k, P12534114157952286678.f1 k = 1 ∨ P12534114157952286678.f1 k = 2 ∨ P12534114157952286678.f1 k = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, hdr _ ih']
        exact ih'
  have hA_apply : ∀ n, P12534114157952286678.a n = ∑ j ∈ Finset.range (n + 1), P12534114157952286678.f1 j := by
    intro n
    simp [P12534114157952286678.a]
  have hAstep : ∀ n, 1 ≤ n → (P12534114157952286678.a n : ℤ) = (P12534114157952286678.a (n - 1) : ℤ) + (P12534114157952286678.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P12534114157952286678.a 0 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P12534114157952286678.a 1 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have ha2 : (P12534114157952286678.a 2 : ℤ) = 3 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : (P12534114157952286678.a 3 : ℤ) = 6 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha4 : (P12534114157952286678.a 4 : ℤ) = 8 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have key : ∀ n, (P12534114157952286678.a n : ℤ) = P1797588909138045173.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hstep := hAstep n (by omega)
        have hstep4 : (P12534114157952286678.a (n - 4) : ℤ) = (P12534114157952286678.a (n - 5) : ℤ) + (P12534114157952286678.f1 (n - 4) : ℤ) := by
          have h := hAstep (n - 4) (by omega)
          have heq : n - 4 - 1 = n - 5 := by omega
          rw [heq] at h
          exact h
        have hfn : P12534114157952286678.f1 n = P12534114157952286678.f1 (n - 4) := by
          rw [hFrec n hn5, hdr _ (hFval (n - 4))]
        rw [hBrec n hn5, ← ih1, ← ih4, ← ih5, hstep, hfn, hstep4]
        ring
  simpa [A047286] using key n

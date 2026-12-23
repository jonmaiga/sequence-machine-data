import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047254.P16875393679944030706.correct : A047254.P16875393679944030706.Spec := by
  intro n
  show (P16875393679944030706.a n : ℤ) = A047254.P975492896153018350.a n
  have hf0 : P16875393679944030706.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P16875393679944030706.f1] using h
  have hf1 : P16875393679944030706.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P16875393679944030706.f1] using h
  have hf2 : P16875393679944030706.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P16875393679944030706.f1] using h
  have hf3 : P16875393679944030706.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P16875393679944030706.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P16875393679944030706.f1 k = SequenceMachineLib.digitalRoot (P16875393679944030706.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 1, 2, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P16875393679944030706.f1, hlt] using h
  have hFval : ∀ k, P16875393679944030706.f1 k = 1 ∨ P16875393679944030706.f1 k = 2 ∨ P16875393679944030706.f1 k = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4]
        rcases ih' with h | h | h <;> rw [h] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hf_eq : ∀ k, 4 ≤ k → P16875393679944030706.f1 k = P16875393679944030706.f1 (k - 3) := by
    intro k hk
    rw [hFrec k hk]
    rcases hFval (k - 3) with h | h | h <;> rw [h] <;> norm_num [SequenceMachineLib.digitalRoot]
  have hb0 : A047254.P975492896153018350.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047254.P975492896153018350.a] using h
  have hb1 : A047254.P975492896153018350.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047254.P975492896153018350.a] using h
  have hb2 : A047254.P975492896153018350.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047254.P975492896153018350.a] using h
  have hb3 : A047254.P975492896153018350.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047254.P975492896153018350.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047254.P975492896153018350.a k = A047254.P975492896153018350.a (k - 1) + A047254.P975492896153018350.a (k - 3) - A047254.P975492896153018350.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047254.P975492896153018350.a, h1, h3, h4] using h
  have hA_apply : ∀ m, P16875393679944030706.a m = ∑ j ∈ Finset.range (m + 1), P16875393679944030706.f1 j := by
    intro m
    simp [P16875393679944030706.a]
  have hAstep : ∀ m, 1 ≤ m → (P16875393679944030706.a m : ℤ) = (P16875393679944030706.a (m - 1) : ℤ) + (P16875393679944030706.f1 m : ℤ) := by
    intro m hm
    rw [hA_apply m, hA_apply (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P16875393679944030706.a 0 : ℤ) = 2 := by
    simp [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P16875393679944030706.a 1 : ℤ) = 3 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1]
  have ha2 : (P16875393679944030706.a 2 : ℤ) = 5 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : (P16875393679944030706.a 3 : ℤ) = 8 := by
    simp [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hMain : ∀ m, (P16875393679944030706.a m : ℤ) = A047254.P975492896153018350.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have hstepm := hAstep m (by omega)
        have hstep3 : (P16875393679944030706.a (m - 3) : ℤ) = (P16875393679944030706.a (m - 4) : ℤ) + (P16875393679944030706.f1 (m - 3) : ℤ) := by
          have h := hAstep (m - 3) (by omega)
          have hEq : m - 3 - 1 = m - 4 := by omega
          rw [hEq] at h
          exact h
        have hf_eqmZ : (P16875393679944030706.f1 m : ℤ) = (P16875393679944030706.f1 (m - 3) : ℤ) := by
          rw [hf_eq m hm4]
        have hB := hBrec m hm4
        linarith [hstepm, hstep3, hf_eqmZ, ih1, ih3, ih4, hB]
  exact hMain n

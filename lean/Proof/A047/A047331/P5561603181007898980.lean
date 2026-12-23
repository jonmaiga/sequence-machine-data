import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=2, a(1)=1, a(2)=2, a(3)=1, a(4)=3` -/
theorem A047331.P5561603181007898980.correct : A047331.P5561603181007898980.Spec := by
  have hf0 : P5561603181007898980.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P5561603181007898980.f1] using h
  have hf1 : P5561603181007898980.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P5561603181007898980.f1] using h
  have hf2 : P5561603181007898980.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P5561603181007898980.f1] using h
  have hf3 : P5561603181007898980.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P5561603181007898980.f1] using h
  have hf4 : P5561603181007898980.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P5561603181007898980.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P5561603181007898980.f1 k = SequenceMachineLib.digitalRoot (P5561603181007898980.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 1, 2, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P5561603181007898980.f1, hlt] using h
  have hb0 : A047331.P11004458046640556631.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb1 : A047331.P11004458046640556631.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb2 : A047331.P11004458046640556631.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb3 : A047331.P11004458046640556631.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb4 : A047331.P11004458046640556631.a 4 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hBrec : ∀ k, 5 ≤ k → A047331.P11004458046640556631.a k = A047331.P11004458046640556631.a (k - 1) + A047331.P11004458046640556631.a (k - 4) - A047331.P11004458046640556631.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 5, 6, 9] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 4 < k := by omega
    have h3 : k - 5 < k := by omega
    simpa [A047331.P11004458046640556631.a, h1, h2, h3] using h
  have hdr_id : ∀ m : ℕ, 1 ≤ m → m ≤ 9 → SequenceMachineLib.digitalRoot (m : ℤ) = m := by
    intro m hm1 hm2
    have hne : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hna : (m : ℤ).natAbs = m := by simp
    have hmod : (m - 1) % 9 = m - 1 := Nat.mod_eq_of_lt (by omega)
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, hna, hmod]
    omega
  have hFbound : ∀ k, 1 ≤ P5561603181007898980.f1 k ∧ P5561603181007898980.f1 k ≤ 9 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, hdr_id _ ih'.1 ih'.2]
        exact ih'
  have hFper : ∀ k, 5 ≤ k → P5561603181007898980.f1 k = P5561603181007898980.f1 (k - 4) := by
    intro k hk
    rw [hFrec k hk, hdr_id _ (hFbound (k - 4)).1 (hFbound (k - 4)).2]
  have hA_apply : ∀ n, P5561603181007898980.a n = ∑ j ∈ Finset.range (n + 1), P5561603181007898980.f1 j := by
    intro n
    simp [P5561603181007898980.a]
  have hAstep : ∀ n, 1 ≤ n → (P5561603181007898980.a n : ℤ) = (P5561603181007898980.a (n - 1) : ℤ) + (P5561603181007898980.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hmain : ∀ n, (P5561603181007898980.a n : ℤ) = A047331.P11004458046640556631.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hstep := hAstep n (by omega)
        have hstep4 := hAstep (n - 4) (by omega)
        have hnm : n - 4 - 1 = n - 5 := by omega
        rw [hnm] at hstep4
        rw [hBrec n hn5, ← ih1, ← ih4, ← ih5, hstep, hFper n hn5]
        linarith [hstep4]
  intro n
  have h := hmain n
  simpa [A047331] using h

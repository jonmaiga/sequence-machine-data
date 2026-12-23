import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4*n, a(n-3))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=3` -/
theorem A047396.P18384890321752447491.correct : A047396.P18384890321752447491.Spec := by
  intro n
  have hfs0 : P18384890321752447491.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4, 3] : List ℕ)
      (fun n f1 => Nat.gcd (4 * n) (f1 (n - 3)))
      (show (0 : ℕ) < ([1, 1, 4, 3] : List ℕ).length by decide)
    simpa [P18384890321752447491.f1] using h
  have hfs1 : P18384890321752447491.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4, 3] : List ℕ)
      (fun n f1 => Nat.gcd (4 * n) (f1 (n - 3)))
      (show (1 : ℕ) < ([1, 1, 4, 3] : List ℕ).length by decide)
    simpa [P18384890321752447491.f1] using h
  have hfs2 : P18384890321752447491.f1 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4, 3] : List ℕ)
      (fun n f1 => Nat.gcd (4 * n) (f1 (n - 3)))
      (show (2 : ℕ) < ([1, 1, 4, 3] : List ℕ).length by decide)
    simpa [P18384890321752447491.f1] using h
  have hfs3 : P18384890321752447491.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 4, 3] : List ℕ)
      (fun n f1 => Nat.gcd (4 * n) (f1 (n - 3)))
      (show (3 : ℕ) < ([1, 1, 4, 3] : List ℕ).length by decide)
    simpa [P18384890321752447491.f1] using h
  have hf : ∀ k, P18384890321752447491.f1 k =
      if k = 0 then 1 else if k % 3 = 1 then 1 else if k % 3 = 2 then 4 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k <;> simp [hfs0, hfs1, hfs2, hfs3]
      · have hkge : 4 ≤ k := by omega
        have hstep : P18384890321752447491.f1 k =
            Nat.gcd (4 * k) (P18384890321752447491.f1 (k - 3)) := by
          have h := SequenceMachineLib.rec_of_le ([1, 1, 4, 3] : List ℕ)
            (fun n f1 => Nat.gcd (4 * n) (f1 (n - 3)))
            (show ([1, 1, 4, 3] : List ℕ).length ≤ k by
              simp only [List.length_cons, List.length_nil]; omega)
          have hlt : k - 3 < k := by omega
          simpa [hlt, P18384890321752447491.f1] using h
        have hprev := ih (k - 3) (by omega)
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hstep, hprev, if_neg hk30, if_neg hk0, hmod]
        by_cases h1 : k % 3 = 1
        · rw [if_pos h1]
          simp
        · by_cases h2 : k % 3 = 2
          · rw [if_neg h1, if_pos h2]
            apply Nat.dvd_antisymm
            · exact Nat.gcd_dvd_right _ _
            · exact Nat.dvd_gcd ⟨k, by ring⟩ (dvd_refl 4)
          · rw [if_neg h1, if_neg h2]
            have hmod0 : k % 3 = 0 := by omega
            have hdvd : 3 ∣ k := Nat.dvd_of_mod_eq_zero hmod0
            obtain ⟨t, ht⟩ := hdvd
            apply Nat.dvd_antisymm
            · exact Nat.gcd_dvd_right _ _
            · exact Nat.dvd_gcd ⟨4 * t, by rw [ht]; ring⟩ (dvd_refl 3)
  have hbs0 : A047396.P3219746775049119401.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([1, 2, 6, 9] : List ℤ).length by decide)
    simpa [A047396.P3219746775049119401.a] using h
  have hbs1 : A047396.P3219746775049119401.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([1, 2, 6, 9] : List ℤ).length by decide)
    simpa [A047396.P3219746775049119401.a] using h
  have hbs2 : A047396.P3219746775049119401.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([1, 2, 6, 9] : List ℤ).length by decide)
    simpa [A047396.P3219746775049119401.a] using h
  have hbs3 : A047396.P3219746775049119401.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([1, 2, 6, 9] : List ℤ).length by decide)
    simpa [A047396.P3219746775049119401.a] using h
  have hA0 : P18384890321752447491.a 0 = 1 := by
    simp [P18384890321752447491.a, Finset.sum_range_succ, hfs0]
  have hA1 : P18384890321752447491.a 1 = 2 := by
    simp [P18384890321752447491.a, Finset.sum_range_succ, hfs0, hfs1]
  have hA2 : P18384890321752447491.a 2 = 6 := by
    simp [P18384890321752447491.a, Finset.sum_range_succ, hfs0, hfs1, hfs2]
  have hA3 : P18384890321752447491.a 3 = 9 := by
    simp [P18384890321752447491.a, Finset.sum_range_succ, hfs0, hfs1, hfs2, hfs3]
  have hmain : ∀ n, (P18384890321752447491.a n : ℤ) =
      A047396.P3219746775049119401.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;>
          simp [hA0, hA1, hA2, hA3, hbs0, hbs1, hbs2, hbs3]
      · have hn4' : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hstepB : A047396.P3219746775049119401.a (m + 4) =
            A047396.P3219746775049119401.a (m + 3) +
            A047396.P3219746775049119401.a (m + 1) -
            A047396.P3219746775049119401.a m := by
          have h := SequenceMachineLib.rec_of_le ([1, 2, 6, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
            (show ([1, 2, 6, 9] : List ℤ).length ≤ m + 4 by
              simp only [List.length_cons, List.length_nil]; omega)
          have e1 : m + 4 - 1 = m + 3 := by omega
          have e2 : m + 4 - 3 = m + 1 := by omega
          have e3 : m + 4 - 4 = m := by omega
          have l1 : m + 3 < m + 4 := by omega
          have l2 : m + 1 < m + 4 := by omega
          have l3 : m < m + 4 := by omega
          simpa [e1, e2, e3, l1, l2, l3, A047396.P3219746775049119401.a] using h
        have hstepA : P18384890321752447491.a (m + 4) =
            P18384890321752447491.a (m + 3) + P18384890321752447491.f1 (m + 4) := by
          have e1 : m + 4 + 1 = (m + 3 + 1) + 1 := by omega
          have e2 : m + 4 = m + 3 + 1 := by omega
          simp only [P18384890321752447491.a, SequenceMachineLib.memo_apply, e1, e2,
            Finset.sum_range_succ]
        have hAm1 : P18384890321752447491.a (m + 1) =
            P18384890321752447491.a m + P18384890321752447491.f1 (m + 1) := by
          simp only [P18384890321752447491.a, SequenceMachineLib.memo_apply,
            Finset.sum_range_succ]
        have hfperiod : P18384890321752447491.f1 (m + 4) =
            P18384890321752447491.f1 (m + 1) := by
          have hmod : (m + 4) % 3 = (m + 1) % 3 := by omega
          rw [hf (m + 4), hf (m + 1), if_neg (show m + 4 ≠ 0 by omega),
            if_neg (show m + 1 ≠ 0 by omega), hmod]
        have ih1 := ih (m + 3) (by omega)
        have ih2 := ih (m + 1) (by omega)
        have ih3 := ih m (by omega)
        have hcast : (P18384890321752447491.a (m + 1) : ℤ) =
            (P18384890321752447491.a m : ℤ) +
            (P18384890321752447491.f1 (m + 1) : ℤ) := by
          rw [hAm1]
          simp
        rw [hstepB, ← ih1, ← ih2, ← ih3, hstepA, hfperiod]
        push_cast
        rw [hcast]
        ring
  simp only [A047396, Nat.add_sub_cancel]
  exact hmain n

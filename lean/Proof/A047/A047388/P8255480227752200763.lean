import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=2` -/
theorem A047388.P8255480227752200763.correct : A047388.P8255480227752200763.Spec := by
  intro n
  have hf0 : P8255480227752200763.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P8255480227752200763.f1] using h
  have hf1 : P8255480227752200763.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P8255480227752200763.f1] using h
  have hf2 : P8255480227752200763.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P8255480227752200763.f1] using h
  have hf3 : P8255480227752200763.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P8255480227752200763.f1] using h
  have hf4 : P8255480227752200763.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P8255480227752200763.f1] using h
  have hFrec : ∀ k, 5 ≤ k → P8255480227752200763.f1 k = SequenceMachineLib.digitalRoot (P8255480227752200763.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 1, 1, 3, 2] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P8255480227752200763.f1, hlt] using h
  have hdr : ∀ m : ℕ, m ≠ 0 → m ≤ 3 → SequenceMachineLib.digitalRoot (m : ℤ) = m := by
    intro m hm0 hmle
    have hm1 : 1 ≤ m := by omega
    interval_cases m <;> norm_num [SequenceMachineLib.digitalRoot]
  have hfprop : ∀ k, P8255480227752200763.f1 k ≤ 3 ∧ (k ≠ 0 → P8255480227752200763.f1 k ≠ 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        have hne : k - 4 ≠ 0 := by omega
        have hpos : P8255480227752200763.f1 (k - 4) ≠ 0 := ih'.2 hne
        rw [hFrec k hk5, hdr (P8255480227752200763.f1 (k - 4)) hpos ih'.1]
        exact ⟨ih'.1, fun _ => hpos⟩
  have hA_apply : ∀ m, P8255480227752200763.a m = ∑ j ∈ Finset.range (m + 1), P8255480227752200763.f1 j := by
    intro m
    simp [P8255480227752200763.a]
  have hAstep : ∀ m, 1 ≤ m → (P8255480227752200763.a m : ℤ) = (P8255480227752200763.a (m - 1) : ℤ) + (P8255480227752200763.f1 m : ℤ) := by
    intro m hm
    rw [hA_apply m, hA_apply (m - 1)]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : P13589031924745103338.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P13589031924745103338.a] using h
  have hb1 : P13589031924745103338.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P13589031924745103338.a] using h
  have hb2 : P13589031924745103338.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P13589031924745103338.a] using h
  have hb3 : P13589031924745103338.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P13589031924745103338.a] using h
  have hb4 : P13589031924745103338.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P13589031924745103338.a] using h
  have hBrec : ∀ k, 5 ≤ k → P13589031924745103338.a k = P13589031924745103338.a (k - 1) + P13589031924745103338.a (k - 4) - P13589031924745103338.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 1, 2, 5, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [P13589031924745103338.a, h1, h4, h5] using h
  have ha0 : (P8255480227752200763.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P8255480227752200763.a 1 : ℤ) = 1 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha2 : (P8255480227752200763.a 2 : ℤ) = 2 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha3 : (P8255480227752200763.a 3 : ℤ) = 5 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have ha4 : (P8255480227752200763.a 4 : ℤ) = 7 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have main : ∀ m, (P8255480227752200763.a m : ℤ) = P13589031924745103338.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      · have hm5 : 5 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have hstep_m : (P8255480227752200763.a m : ℤ) = (P8255480227752200763.a (m - 1) : ℤ) + (P8255480227752200763.f1 m : ℤ) := hAstep m (by omega)
        have hstep4_raw := hAstep (m - 4) (by omega)
        have hsub : m - 4 - 1 = m - 5 := by omega
        rw [hsub] at hstep4_raw
        have hf_eq : P8255480227752200763.f1 m = P8255480227752200763.f1 (m - 4) := by
          rw [hFrec m hm5]
          exact hdr (P8255480227752200763.f1 (m - 4)) ((hfprop (m - 4)).2 (by omega)) (hfprop (m - 4)).1
        have hf_eq_int : (P8255480227752200763.f1 m : ℤ) = (P8255480227752200763.f1 (m - 4) : ℤ) := by exact_mod_cast hf_eq
        rw [hstep_m, hBrec m hm5, ← ih1, ← ih4, ← ih5]
        linear_combination hf_eq_int - hstep4_raw
  exact main n

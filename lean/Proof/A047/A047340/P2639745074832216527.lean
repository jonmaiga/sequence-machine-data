import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=3` -/
theorem A047340.P2639745074832216527.correct : A047340.P2639745074832216527.Spec := by
  intro n
  have htarget : A047340 (n + 1) = P7029948353706989535.a n := by
    simp [A047340]
  rw [htarget]
  have hf0 : P2639745074832216527.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P2639745074832216527.f1] using h
  have hf1 : P2639745074832216527.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P2639745074832216527.f1] using h
  have hf2 : P2639745074832216527.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P2639745074832216527.f1] using h
  have hf3 : P2639745074832216527.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P2639745074832216527.f1] using h
  have hf4 : P2639745074832216527.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P2639745074832216527.f1] using h
  have hb0 : P7029948353706989535.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P7029948353706989535.a] using h
  have hb1 : P7029948353706989535.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P7029948353706989535.a] using h
  have hb2 : P7029948353706989535.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P7029948353706989535.a] using h
  have hb3 : P7029948353706989535.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P7029948353706989535.a] using h
  have hb4 : P7029948353706989535.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P7029948353706989535.a] using h
  have hFrec : ∀ k, 5 ≤ k → P2639745074832216527.f1 k = SequenceMachineLib.digitalRoot (P2639745074832216527.f1 (k - 4) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 1, 1, 3] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P2639745074832216527.f1, hlt] using h
  have hBrec : ∀ k, 5 ≤ k → P7029948353706989535.a k = P7029948353706989535.a (k - 1) + P7029948353706989535.a (k - 4) - P7029948353706989535.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [P7029948353706989535.a, h1, h4, h5] using h
  have hFform : ∀ k, P2639745074832216527.f1 k = if k % 4 = 0 then (if k = 0 then 0 else 3) else if k % 4 = 1 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        rw [hFrec k hk5, ih']
        by_cases h0 : (k - 4) % 4 = 0
        · have hk0 : k % 4 = 0 := by omega
          have hkne : k ≠ 0 := by omega
          have hkne4 : k - 4 ≠ 0 := by omega
          simp [h0, hk0, hkne, hkne4]
          norm_num [SequenceMachineLib.digitalRoot]
        · by_cases h1 : (k - 4) % 4 = 1
          · have hk0 : k % 4 ≠ 0 := by omega
            have hk1 : k % 4 = 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hk0 : k % 4 ≠ 0 := by omega
            have hk1 : k % 4 ≠ 1 := by omega
            simp [h0, h1, hk0, hk1]
            norm_num [SequenceMachineLib.digitalRoot]
  have hA_apply : ∀ n, P2639745074832216527.a n = ∑ j ∈ Finset.range (n + 1), P2639745074832216527.f1 j := by
    intro n
    simp [P2639745074832216527.a]
  have hAstep : ∀ n, 1 ≤ n → (P2639745074832216527.a n : ℤ) = (P2639745074832216527.a (n - 1) : ℤ) + (P2639745074832216527.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P2639745074832216527.a 0 : ℤ) = 0 := by
    norm_num [hA_apply, Finset.sum_range_succ, hf0]
  have ha1 : (P2639745074832216527.a 1 : ℤ) = 2 := by
    have h := hAstep 1 (by omega)
    simpa [ha0, hf1] using h
  have ha2 : (P2639745074832216527.a 2 : ℤ) = 3 := by
    have h := hAstep 2 (by omega)
    simpa [ha1, hf2] using h
  have ha3 : (P2639745074832216527.a 3 : ℤ) = 4 := by
    have h := hAstep 3 (by omega)
    simpa [ha2, hf3] using h
  have ha4 : (P2639745074832216527.a 4 : ℤ) = 7 := by
    have h := hAstep 4 (by omega)
    simpa [ha3, hf4] using h
  have key : ∀ m, (P2639745074832216527.a m : ℤ) = P7029948353706989535.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      · have hm5 : 5 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have hstepm := hAstep m (by omega)
        have hstepm4 := hAstep (m - 4) (by omega)
        have hsub : m - 4 - 1 = m - 5 := by omega
        rw [hsub] at hstepm4
        have hbm := hBrec m hm5
        have hfm : P2639745074832216527.f1 m = SequenceMachineLib.digitalRoot (P2639745074832216527.f1 (m - 4) : ℤ) := hFrec m hm5
        have hm4ne : m - 4 ≠ 0 := by omega
        have hdr : SequenceMachineLib.digitalRoot (P2639745074832216527.f1 (m - 4) : ℤ) = P2639745074832216527.f1 (m - 4) := by
          rw [hFform (m - 4)]
          by_cases h0 : (m - 4) % 4 = 0
          · simp [h0, hm4ne]
            norm_num [SequenceMachineLib.digitalRoot]
          · by_cases h1 : (m - 4) % 4 = 1
            · simp [h0, h1]
              norm_num [SequenceMachineLib.digitalRoot]
            · simp [h0, h1]
              norm_num [SequenceMachineLib.digitalRoot]
        have hfm_eq : P2639745074832216527.f1 m = P2639745074832216527.f1 (m - 4) := by
          rw [hfm, hdr]
        have hfm_int : (P2639745074832216527.f1 m : ℤ) = (P2639745074832216527.f1 (m - 4) : ℤ) := by
          exact_mod_cast hfm_eq
        linarith [ih1, ih4, ih5, hstepm, hstepm4, hbm, hfm_int]
  exact key n

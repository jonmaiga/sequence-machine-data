import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1` -/
theorem A047267.P17507121961101245948.correct : A047267.P17507121961101245948.Spec := by
  intro n
  have hf0 : P17507121961101245948.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P17507121961101245948.f1] using h
  have hf1 : P17507121961101245948.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P17507121961101245948.f1] using h
  have hf2 : P17507121961101245948.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P17507121961101245948.f1] using h
  have hf3 : P17507121961101245948.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℕ), 2, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P17507121961101245948.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P17507121961101245948.f1 k = SequenceMachineLib.digitalRoot (P17507121961101245948.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℕ), 2, 3, 1] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P17507121961101245948.f1, hlt] using h
  have hdr : ∀ m : ℕ, m ≤ 3 → SequenceMachineLib.digitalRoot (m : ℤ) = m := by
    intro m hm
    interval_cases m <;> norm_num [SequenceMachineLib.digitalRoot]
  have hFbound : ∀ k, P17507121961101245948.f1 k ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        rw [hFrec k hk4, hdr (P17507121961101245948.f1 (k - 3)) ih']
        exact ih'
  have hb0 : A047267.P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb1 : A047267.P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb2 : A047267.P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hb3 : A047267.P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047267.P9445888636316524669.a k = A047267.P9445888636316524669.a (k - 1) + A047267.P9445888636316524669.a (k - 3) - A047267.P9445888636316524669.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047267.P9445888636316524669.a, h1, h3, h4] using h
  have hA_apply : ∀ n, P17507121961101245948.a n = ∑ j ∈ Finset.range (n + 1), P17507121961101245948.f1 j := by
    intro n
    simp [P17507121961101245948.a]
  have hAstep : ∀ n, 1 ≤ n → (P17507121961101245948.a n : ℤ) = (P17507121961101245948.a (n - 1) : ℤ) + (P17507121961101245948.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : (P17507121961101245948.a 0 : ℤ) = 0 := by
    rw [hA_apply 0]
    simp [hf0]
  have ha1 : (P17507121961101245948.a 1 : ℤ) = 2 := by
    rw [hA_apply 1]
    simp [Finset.sum_range_succ, hf0, hf1]
  have ha2 : (P17507121961101245948.a 2 : ℤ) = 5 := by
    rw [hA_apply 2]
    simp [Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : (P17507121961101245948.a 3 : ℤ) = 6 := by
    rw [hA_apply 3]
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hmain : ∀ m, (P17507121961101245948.a m : ℤ) = A047267.P9445888636316524669.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have hstep : (P17507121961101245948.a m : ℤ) = (P17507121961101245948.a (m - 1) : ℤ) + (P17507121961101245948.f1 m : ℤ) := hAstep m (by omega)
        have hstep3 : (P17507121961101245948.a (m - 3) : ℤ) = (P17507121961101245948.a (m - 4) : ℤ) + (P17507121961101245948.f1 (m - 3) : ℤ) := by
          have h := hAstep (m - 3) (by omega)
          have he : m - 3 - 1 = m - 4 := by omega
          rw [he] at h
          exact h
        have hf_eq : P17507121961101245948.f1 m = P17507121961101245948.f1 (m - 3) := by
          rw [hFrec m hm4, hdr (P17507121961101245948.f1 (m - 3)) (hFbound (m - 3))]
        have hf_eqZ : (P17507121961101245948.f1 m : ℤ) = (P17507121961101245948.f1 (m - 3) : ℤ) := by exact_mod_cast hf_eq
        rw [hstep, ih1, hBrec m hm4, ← ih3, ← ih4, hf_eqZ, hstep3]
        ring
  simpa [A047267] using hmain n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-2)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=1` -/
theorem A047283.P2364103934381488795.correct : A047283.P2364103934381488795.Spec := by
  intro n
  have hf0val : P2364103934381488795.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P2364103934381488795.f1] using h
  have hf1val : P2364103934381488795.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P2364103934381488795.f1] using h
  have hf2val : P2364103934381488795.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P2364103934381488795.f1] using h
  have hf3val : P2364103934381488795.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 3) (by norm_num)
    simpa [P2364103934381488795.f1] using h
  have hf4val : P2364103934381488795.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := 4) (by norm_num)
    simpa [P2364103934381488795.f1] using h
  have hb0val : A047283.P17203923763404339811.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by norm_num)
    simpa [A047283.P17203923763404339811.a] using h
  have hb1val : A047283.P17203923763404339811.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by norm_num)
    simpa [A047283.P17203923763404339811.a] using h
  have hb2val : A047283.P17203923763404339811.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by norm_num)
    simpa [A047283.P17203923763404339811.a] using h
  have hb3val : A047283.P17203923763404339811.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by norm_num)
    simpa [A047283.P17203923763404339811.a] using h
  have hb4val : A047283.P17203923763404339811.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by norm_num)
    simpa [A047283.P17203923763404339811.a] using h
  have hf_rec : ∀ m, 5 ≤ m → P2364103934381488795.f1 m =
      P2364103934381488795.f1 (m - 4) ^ P2364103934381488795.f1 (m - 2) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 1] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 2)) (n := m) (by simpa using hm)
    simpa [P2364103934381488795.f1, (show m - 4 < m by omega),
      (show m - 2 < m by omega)] using h
  have hb_rec : ∀ m, 5 ≤ m → A047283.P17203923763404339811.a m =
      A047283.P17203923763404339811.a (m - 1) +
        A047283.P17203923763404339811.a (m - 4) -
        A047283.P17203923763404339811.a (m - 5) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m) (by simpa using hm)
    simpa [A047283.P17203923763404339811.a, (show m - 1 < m by omega),
      (show m - 4 < m by omega), (show m - 5 < m by omega)] using h
  have hf_formula : ∀ m, P2364103934381488795.f1 m =
      if m = 0 then 0 else if m % 4 = 1 then 1 else if m % 4 = 2 then 2
        else if m % 4 = 3 then 3 else 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm5 : m < 5
      · interval_cases m <;> norm_num [hf0val, hf1val, hf2val, hf3val, hf4val]
      · push Not at hm5
        rw [hf_rec m hm5, ih (m - 4) (by omega), ih (m - 2) (by omega)]
        have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · have h4 : (m - 4) % 4 = 0 := by omega
          have h2 : (m - 2) % 4 = 2 := by omega
          norm_num [h, h4, h2, (show m ≠ 0 by omega),
            (show m - 4 ≠ 0 by omega), (show m - 2 ≠ 0 by omega)]
        · have h4 : (m - 4) % 4 = 1 := by omega
          have h2 : (m - 2) % 4 = 3 := by omega
          norm_num [h, h4, h2, (show m ≠ 0 by omega),
            (show m - 4 ≠ 0 by omega), (show m - 2 ≠ 0 by omega)]
        · have h4 : (m - 4) % 4 = 2 := by omega
          have h2 : (m - 2) % 4 = 0 := by omega
          norm_num [h, h4, h2, (show m ≠ 0 by omega),
            (show m - 4 ≠ 0 by omega), (show m - 2 ≠ 0 by omega)]
        · have h4 : (m - 4) % 4 = 3 := by omega
          have h2 : (m - 2) % 4 = 1 := by omega
          norm_num [h, h4, h2, (show m ≠ 0 by omega),
            (show m - 4 ≠ 0 by omega), (show m - 2 ≠ 0 by omega)]
  have hf_period5 : ∀ k, P2364103934381488795.f1 (k + 5) =
      P2364103934381488795.f1 (k + 1) := by
    intro k
    simp [hf_formula (k + 5), hf_formula (k + 1),
      (show (k + 5) % 4 = (k + 1) % 4 by omega),
      (show k + 5 ≠ 0 by omega), (show k + 1 ≠ 0 by omega)]
  have hmain : ∀ m, ((∑ j ∈ Finset.range (m + 1),
        P2364103934381488795.f1 j) : ℤ) =
      A047283.P17203923763404339811.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [Finset.sum_range_succ, hf0val, hf1val,
          hf2val, hf3val, hf4val, hb0val, hb1val, hb2val, hb3val, hb4val]
      · push Not at hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
        have ih4 := ih (k + 4) (by omega)
        have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hb5 : A047283.P17203923763404339811.a (k + 5) =
            A047283.P17203923763404339811.a (k + 4) +
              A047283.P17203923763404339811.a (k + 1) -
              A047283.P17203923763404339811.a k := by
          have h := hb_rec (k + 5) (by omega)
          rwa [show k + 5 - 1 = k + 4 by omega,
            show k + 5 - 4 = k + 1 by omega,
            show k + 5 - 5 = k by omega] at h
        have hcast5 : ((∑ j ∈ Finset.range (k + 5 + 1),
              P2364103934381488795.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range (k + 4 + 1),
              P2364103934381488795.f1 j) : ℤ) +
              ((P2364103934381488795.f1 (k + 5) : ℕ) : ℤ) := by
          rw [show k + 5 = k + 4 + 1 by omega, Finset.sum_range_succ]
        have hcast1 : ((∑ j ∈ Finset.range (k + 1 + 1),
              P2364103934381488795.f1 j) : ℤ) =
            ((∑ j ∈ Finset.range (k + 1),
              P2364103934381488795.f1 j) : ℤ) +
              ((P2364103934381488795.f1 (k + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_range_succ]
        have hcastperiod : ((P2364103934381488795.f1 (k + 5) : ℕ) : ℤ) =
            ((P2364103934381488795.f1 (k + 1) : ℕ) : ℤ) := by
          rw [hf_period5 k]
        omega
  have hnmain := hmain n
  simpa [P2364103934381488795.a, A047283] using hnmain

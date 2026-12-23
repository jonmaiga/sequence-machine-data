import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((3*n)%4)%3]+n` -/
theorem A047291.P10659092423542779510.correct : A047291.P10659092423542779510.Spec := by
  intro n
  have hb0 : P10386418737795824372.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P10386418737795824372.a] using h
  have hb1 : P10386418737795824372.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P10386418737795824372.a] using h
  have hb2 : P10386418737795824372.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P10386418737795824372.a] using h
  have hb3 : P10386418737795824372.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P10386418737795824372.a] using h
  have hb4 : P10386418737795824372.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P10386418737795824372.a] using h
  have ha0 : (P10659092423542779510.a 0 : ℤ) = 0 := by
    norm_num [P10659092423542779510.a, P10659092423542779510.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha1 : (P10659092423542779510.a 1 : ℤ) = 1 := by
    norm_num [P10659092423542779510.a, P10659092423542779510.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha2 : (P10659092423542779510.a 2 : ℤ) = 4 := by
    norm_num [P10659092423542779510.a, P10659092423542779510.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha3 : (P10659092423542779510.a 3 : ℤ) = 6 := by
    norm_num [P10659092423542779510.a, P10659092423542779510.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha4 : (P10659092423542779510.a 4 : ℤ) = 7 := by
    norm_num [P10659092423542779510.a, P10659092423542779510.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hdiff : ∀ k : ℕ, 1 ≤ k → (P10659092423542779510.a k : ℤ) = (P10659092423542779510.a (k - 1) : ℤ) + (P10659092423542779510.f1 k : ℤ) + 1 := by
    intro k hk
    have hk1 : (k - 1) + 1 = k := by omega
    have hnat : P10659092423542779510.a k = P10659092423542779510.a (k - 1) + P10659092423542779510.f1 k + 1 := by
      simp only [P10659092423542779510.a, SequenceMachineLib.memo_apply]
      rw [hk1, Finset.sum_range_succ]
      omega
    exact_mod_cast hnat
  have hper : ∀ m : ℕ, P10659092423542779510.f1 (m + 4) = P10659092423542779510.f1 m := by
    intro m
    simp only [P10659092423542779510.f1, SequenceMachineLib.memo_apply]
    have hmod : 3 * (m + 4) % 4 = 3 * m % 4 := by omega
    rw [hmod]
  have key : ∀ m : ℕ, (P10659092423542779510.a m : ℤ) = P10386418737795824372.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hlt : m < 5
      · interval_cases m <;> simp [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4]
      · have hge : 5 ≤ m := by omega
        have hstep : P10386418737795824372.a m = P10386418737795824372.a (m - 1) + P10386418737795824372.a (m - 4) - P10386418737795824372.a (m - 5) := by
          have hlen : ([0, 1, 4, 6, 7] : List ℤ).length ≤ m := by simpa using hge
          have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          have c1 : m - 1 < m := by omega
          have c4 : m - 4 < m := by omega
          have c5 : m - 5 < m := by omega
          simpa [P10386418737795824372.a, c1, c4, c5] using h
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        rw [hstep, ← ih1, ← ih4, ← ih5]
        have hd_m := hdiff m (by omega)
        have hd_4 := hdiff (m - 4) (by omega)
        have h45 : m - 4 - 1 = m - 5 := by omega
        rw [h45] at hd_4
        have hfn : P10659092423542779510.f1 m = P10659092423542779510.f1 (m - 4) := by
          have hper_m := hper (m - 4)
          have hm_eq : m - 4 + 4 = m := by omega
          rw [hm_eq] at hper_m
          exact hper_m
        have hfcast : (P10659092423542779510.f1 m : ℤ) = (P10659092423542779510.f1 (m - 4) : ℤ) := by rw [hfn]
        rw [hd_m, hd_4, hfcast]
        ring
  have hsub : n + 1 - 1 = n := by omega
  simp only [A047291, hsub]
  exact key n

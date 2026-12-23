import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2, a(4)=1` -/
theorem A047291.P9008625034519959904.correct : A047291.P9008625034519959904.Spec := by
  intro n
  have hf0 : P9008625034519959904.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (0 : ℕ) < ([0, 1, 3, 2, 1] : List ℕ).length by decide)
    simpa [P9008625034519959904.f1] using h
  have hf1 : P9008625034519959904.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (1 : ℕ) < ([0, 1, 3, 2, 1] : List ℕ).length by decide)
    simpa [P9008625034519959904.f1] using h
  have hf2 : P9008625034519959904.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (2 : ℕ) < ([0, 1, 3, 2, 1] : List ℕ).length by decide)
    simpa [P9008625034519959904.f1] using h
  have hf3 : P9008625034519959904.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (3 : ℕ) < ([0, 1, 3, 2, 1] : List ℕ).length by decide)
    simpa [P9008625034519959904.f1] using h
  have hf4 : P9008625034519959904.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (4 : ℕ) < ([0, 1, 3, 2, 1] : List ℕ).length by decide)
    simpa [P9008625034519959904.f1] using h
  have hf : ∀ k, P9008625034519959904.f1 k = if k = 0 then 0 else if k % 4 = 2 then 3 else if k % 4 = 3 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk5 : k < 5
      · interval_cases k <;> norm_num [hf0, hf1, hf2, hf3, hf4]
      · have hk : 5 ≤ k := by omega
        have hlen : ([0, 1, 3, 2, 1] : List ℕ).length ≤ k := by
          simp only [List.length_cons, List.length_nil]
          omega
        have hstep : P9008625034519959904.f1 k = Nat.gcd 6 (P9008625034519959904.f1 (k - 4)) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 2, 1] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) hlen
          have hlt : k - 4 < k := by omega
          simpa [hlt, P9008625034519959904.f1] using h
        have ihk := ih (k - 4) (by omega)
        have hmod : (k - 4) % 4 = k % 4 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk40 : k - 4 ≠ 0 := by omega
        rw [hstep, ihk]
        have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hcases with h | h | h | h <;> simp [hk0, hk40, hmod, h] <;> decide
  have hf_eq : ∀ m, 5 ≤ m → P9008625034519959904.f1 m = P9008625034519959904.f1 (m - 4) := by
    intro m hm
    rw [hf m, hf (m - 4)]
    have hmod : (m - 4) % 4 = m % 4 := by omega
    have hm0 : m ≠ 0 := by omega
    have hm40 : m - 4 ≠ 0 := by omega
    simp [hm0, hm40, hmod]
  have ha_step : ∀ m, 1 ≤ m → P9008625034519959904.a m = P9008625034519959904.a (m - 1) + P9008625034519959904.f1 m := by
    intro m hm
    have hm1 : m - 1 + 1 = m := by omega
    have h2 : P9008625034519959904.a (m - 1) = ∑ j ∈ Finset.range m, P9008625034519959904.f1 j := by
      simp only [P9008625034519959904.a, SequenceMachineLib.memo_apply, hm1]
    rw [h2]
    simp only [P9008625034519959904.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha0 : P9008625034519959904.a 0 = 0 := by
    simp [P9008625034519959904.a, Finset.sum_range_succ, hf0]
  have ha1 : P9008625034519959904.a 1 = 1 := by
    simp [P9008625034519959904.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P9008625034519959904.a 2 = 4 := by
    simp [P9008625034519959904.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P9008625034519959904.a 3 = 6 := by
    simp [P9008625034519959904.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha4 : P9008625034519959904.a 4 = 7 := by
    simp [P9008625034519959904.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hB0 : A047291.P10386418737795824372.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (0 : ℕ) < ([0, 1, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB1 : A047291.P10386418737795824372.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (1 : ℕ) < ([0, 1, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB2 : A047291.P10386418737795824372.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (2 : ℕ) < ([0, 1, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB3 : A047291.P10386418737795824372.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (3 : ℕ) < ([0, 1, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hB4 : A047291.P10386418737795824372.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (4 : ℕ) < ([0, 1, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047291.P10386418737795824372.a] using h
  have hBstep : ∀ m, 5 ≤ m → A047291.P10386418737795824372.a m = A047291.P10386418737795824372.a (m - 1) + A047291.P10386418737795824372.a (m - 4) - A047291.P10386418737795824372.a (m - 5) := by
    intro m hm
    have hlen : ([0, 1, 4, 6, 7] : List ℤ).length ≤ m := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
    have h1 : m - 1 < m := by omega
    have h4 : m - 4 < m := by omega
    have h5 : m - 5 < m := by omega
    simpa [A047291.P10386418737795824372.a, h1, h4, h5] using h
  have hmain : ∀ m, (P9008625034519959904.a m : ℤ) = A047291.P10386418737795824372.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm5 : m < 5
      · interval_cases m <;> norm_num [ha0, ha1, ha2, ha3, ha4, hB0, hB1, hB2, hB3, hB4]
      · have hm : 5 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have hB := hBstep m hm
        have ha_n : (P9008625034519959904.a m : ℤ) = (P9008625034519959904.a (m - 1) : ℤ) + (P9008625034519959904.f1 m : ℤ) := by
          exact_mod_cast ha_step m (by omega)
        have ha_n4 : (P9008625034519959904.a (m - 4) : ℤ) = (P9008625034519959904.a (m - 5) : ℤ) + (P9008625034519959904.f1 (m - 4) : ℤ) := by
          have h := ha_step (m - 4) (by omega)
          have hsub : m - 4 - 1 = m - 5 := by omega
          rw [hsub] at h
          exact_mod_cast h
        have hfn : (P9008625034519959904.f1 m : ℤ) = (P9008625034519959904.f1 (m - 4) : ℤ) := by
          exact_mod_cast hf_eq m hm
        omega
  simpa [A047291] using hmain n

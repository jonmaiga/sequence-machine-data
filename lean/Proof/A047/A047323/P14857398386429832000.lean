import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/(4-a(n-3))]` with `a(0)=2, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047323.P14857398386429832000.correct : A047323.P14857398386429832000.Spec := by
  show ∀ n, P14857398386429832000.a n = (A047323 (n + 1) : ℚ)
  have hf : ∀ k : ℕ, P14857398386429832000.f1 k = if k = 0 then (2 : ℚ) else if k % 3 = 2 then 1 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · have h0 := SequenceMachineLib.rec_of_lt [(2 : ℚ), 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 0) (by decide)
          simpa [P14857398386429832000.f1] using h0
        · have h1 := SequenceMachineLib.rec_of_lt [(2 : ℚ), 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 1) (by decide)
          simpa [P14857398386429832000.f1] using h1
        · have h2 := SequenceMachineLib.rec_of_lt [(2 : ℚ), 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 2) (by decide)
          simpa [P14857398386429832000.f1] using h2
        · have h3 := SequenceMachineLib.rec_of_lt [(2 : ℚ), 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 3) (by decide)
          simpa [P14857398386429832000.f1] using h3
      · have hk4 : 4 ≤ k := by omega
        have hstep : P14857398386429832000.f1 k = 3 / (4 - P14857398386429832000.f1 (k - 3)) := by
          have h1 := SequenceMachineLib.rec_of_le [(2 : ℚ), 3, 1, 3] (fun n f1 => 3 / (4 - f1 (n - 3))) (n := k) hk4
          have hlt : k - 3 < k := by omega
          simpa [P14857398386429832000.f1, hlt] using h1
        have hprev := ih (k - 3) (by omega)
        rw [hstep, hprev]
        have hk0 : ¬ k = 0 := by omega
        have hk30 : ¬ k - 3 = 0 := by omega
        by_cases hkm : k % 3 = 2
        · have hmod : (k - 3) % 3 = 2 := by omega
          simp only [if_neg hk0, if_neg hk30, if_pos hkm, if_pos hmod]
          norm_num
        · have hmod : ¬ (k - 3) % 3 = 2 := by omega
          simp only [if_neg hk0, if_neg hk30, if_neg hkm, if_neg hmod]
          norm_num
  have hf0 : P14857398386429832000.f1 0 = 2 := by simpa using hf 0
  have hf1 : P14857398386429832000.f1 1 = 3 := by simpa using hf 1
  have hf2 : P14857398386429832000.f1 2 = 1 := by simpa using hf 2
  have hf3 : P14857398386429832000.f1 3 = 3 := by simpa using hf 3
  have hb0 : A047323.P3537083881865610159.a 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047323.P3537083881865610159.a] using h0
  have hb1 : A047323.P3537083881865610159.a 1 = 5 := by
    have h1 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047323.P3537083881865610159.a] using h1
  have hb2 : A047323.P3537083881865610159.a 2 = 6 := by
    have h2 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047323.P3537083881865610159.a] using h2
  have hb3 : A047323.P3537083881865610159.a 3 = 9 := by
    have h3 := SequenceMachineLib.rec_of_lt [(2 : ℤ), 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047323.P3537083881865610159.a] using h3
  have hmain : ∀ k : ℕ, (A047323.P3537083881865610159.a k : ℚ) = ∑ j ∈ Finset.range (k + 1), P14857398386429832000.f1 j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hb_step : A047323.P3537083881865610159.a k = A047323.P3537083881865610159.a (k - 1) + A047323.P3537083881865610159.a (k - 3) - A047323.P3537083881865610159.a (k - 4) := by
          have h1 := SequenceMachineLib.rec_of_le [(2 : ℤ), 5, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) hk4
          have hlt1 : k - 1 < k := by omega
          have hlt3 : k - 3 < k := by omega
          have hlt4 : k - 4 < k := by omega
          simpa [A047323.P3537083881865610159.a, hlt1, hlt3, hlt4] using h1
        have ih1 := ih (k - 1) (by omega)
        have ih3 := ih (k - 3) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have hperiod : P14857398386429832000.f1 k = P14857398386429832000.f1 (k - 3) := by
          rw [hf k, hf (k - 3)]
          have hk0 : ¬ k = 0 := by omega
          have hk30 : ¬ k - 3 = 0 := by omega
          have hmod : (k - 3) % 3 = k % 3 := by omega
          simp only [if_neg hk0, if_neg hk30, hmod]
        have hSk : (∑ j ∈ Finset.range (k + 1), P14857398386429832000.f1 j) = (∑ j ∈ Finset.range ((k - 1) + 1), P14857398386429832000.f1 j) + P14857398386429832000.f1 k := by
          have e1 : k + 1 = ((k - 1) + 1) + 1 := by omega
          rw [e1, Finset.sum_range_succ, show (k - 1) + 1 = k by omega]
        have hSk3 : (∑ j ∈ Finset.range ((k - 3) + 1), P14857398386429832000.f1 j) = (∑ j ∈ Finset.range ((k - 4) + 1), P14857398386429832000.f1 j) + P14857398386429832000.f1 (k - 3) := by
          have e3 : (k - 3) + 1 = ((k - 4) + 1) + 1 := by omega
          rw [e3, Finset.sum_range_succ, show (k - 4) + 1 = k - 3 by omega]
        have hbq : (A047323.P3537083881865610159.a k : ℚ) = (A047323.P3537083881865610159.a (k - 1) : ℚ) + (A047323.P3537083881865610159.a (k - 3) : ℚ) - (A047323.P3537083881865610159.a (k - 4) : ℚ) := by
          rw [hb_step]
          push_cast
          ring
        rw [hbq, ih1, ih3, ih4, hSk, hSk3, hperiod]
        ring
  intro n
  simpa [P14857398386429832000.a, A047323] using (hmain n).symm

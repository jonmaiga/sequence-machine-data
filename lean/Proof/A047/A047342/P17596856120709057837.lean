import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047342.P17596856120709057837.correct : A047342.P17596856120709057837.Spec := by
  intro n
  have hf0 : P17596856120709057837.f1 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 1, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 0) (by decide)
  have hf1 : P17596856120709057837.f1 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 1, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 1) (by decide)
  have hf2 : P17596856120709057837.f1 2 = 1 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 1, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 2) (by decide)
  have hf3 : P17596856120709057837.f1 3 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 1, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 3) (by decide)
  have hb0 : P2366620083164869497.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
  have hb1 : P2366620083164869497.a 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
  have hb2 : P2366620083164869497.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
  have hb3 : P2366620083164869497.a 3 = 7 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
  have hfstep : ∀ m : ℕ, 4 ≤ m →
      P17596856120709057837.f1 m = Nat.lor 1 (P17596856120709057837.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 3, 1, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := m) (by simpa using hm)
    simp only [P17596856120709057837.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hbstep : ∀ m : ℕ, 4 ≤ m →
      P2366620083164869497.a m =
        P2366620083164869497.a (m - 1) + P2366620083164869497.a (m - 3) -
          P2366620083164869497.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    simp only [P2366620083164869497.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega,
      show m - 4 < m by omega]
  have hf_val : ∀ m : ℕ, 1 ≤ m →
      P17596856120709057837.f1 m = 1 ∨ P17596856120709057837.f1 m = 3 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih hm1
    by_cases hm : m < 4
    · interval_cases m <;> simp [hf1, hf2, hf3]
    · have hm4 : 4 ≤ m := by omega
      rw [hfstep m hm4]
      rcases ih (m - 3) (by omega) (by omega) with h | h <;> rw [h] <;> decide
  have hf_period : ∀ m : ℕ, 4 ≤ m →
      P17596856120709057837.f1 m = P17596856120709057837.f1 (m - 3) := by
    intro m hm4
    rw [hfstep m hm4]
    rcases hf_val (m - 3) (by omega) with h | h <;> rw [h] <;> decide
  have hsum : ∀ k : ℕ, P17596856120709057837.a (k + 1) =
      P17596856120709057837.a k + P17596856120709057837.f1 (k + 1) := by
    intro k
    simp only [P17596856120709057837.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P17596856120709057837.a 0 = 0 := by
    simp [P17596856120709057837.a, hf0]
  have ha1 : P17596856120709057837.a 1 = 3 := by
    simpa [ha0, hf1] using hsum 0
  have ha2 : P17596856120709057837.a 2 = 4 := by
    simpa [ha1, hf2] using hsum 1
  have ha3 : P17596856120709057837.a 3 = 7 := by
    simpa [ha2, hf3] using hsum 2
  have hEq : ∀ m : ℕ, (P17596856120709057837.a m : ℤ) =
      P2366620083164869497.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · have hm4 : 4 ≤ m := by omega
      have e1 : P17596856120709057837.a m =
          P17596856120709057837.a (m - 1) + P17596856120709057837.f1 m := by
        have h := hsum (m - 1)
        have hm_eq : m - 1 + 1 = m := by omega
        rw [hm_eq] at h
        exact h
      have e2 : P17596856120709057837.a (m - 3) =
          P17596856120709057837.a (m - 4) + P17596856120709057837.f1 (m - 3) := by
        have h := hsum (m - 4)
        have hm_eq : m - 4 + 1 = m - 3 := by omega
        rw [hm_eq] at h
        exact h
      have hper := hf_period m hm4
      have e1z : (P17596856120709057837.a m : ℤ) =
          (P17596856120709057837.a (m - 1) : ℤ) +
            (P17596856120709057837.f1 m : ℤ) := by
        exact_mod_cast e1
      have e2z : (P17596856120709057837.a (m - 3) : ℤ) =
          (P17596856120709057837.a (m - 4) : ℤ) +
            (P17596856120709057837.f1 (m - 3) : ℤ) := by
        exact_mod_cast e2
      have hperz : (P17596856120709057837.f1 m : ℤ) =
          (P17596856120709057837.f1 (m - 3) : ℤ) := by
        exact_mod_cast hper
      rw [hbstep m hm4, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
        ← ih (m - 4) (by omega)]
      omega
  simp only [A047342, Nat.add_sub_cancel]
  exact hEq n

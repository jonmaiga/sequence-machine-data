import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-a(n-1)*a(n-2)]` with `a(0)=0, a(1)=5, a(2)=1` -/
theorem A047320.P9813676438945497747.correct : A047320.P9813676438945497747.Spec := by
  have hf0 : P9813676438945497747.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 1] (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 0) (by simp)
    simpa [P9813676438945497747.f1] using h
  have hf1 : P9813676438945497747.f1 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 1] (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 1) (by simp)
    simpa [P9813676438945497747.f1] using h
  have hf2 : P9813676438945497747.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 1] (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 2) (by simp)
    simpa [P9813676438945497747.f1] using h
  have hfstep : ∀ m : ℕ, P9813676438945497747.f1 (m + 3) = 6 - P9813676438945497747.f1 (m + 2) * P9813676438945497747.f1 (m + 1) := by
    intro m
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 5, 1] (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := m + 3) (by simp)
    have e1 : m + 3 - 1 = m + 2 := by omega
    have e2 : m + 3 - 2 = m + 1 := by omega
    have l1 : m + 2 < m + 3 := by omega
    have l2 : m + 1 < m + 3 := by omega
    simpa [P9813676438945497747.f1, e1, e2, l1, l2] using h
  have hb0 : P2280778315708017815.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [P2280778315708017815.a] using h
  have hb1 : P2280778315708017815.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [P2280778315708017815.a] using h
  have hb2 : P2280778315708017815.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [P2280778315708017815.a] using h
  have hb3 : P2280778315708017815.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [P2280778315708017815.a] using h
  have hbstep : ∀ m : ℕ, P2280778315708017815.a (m + 4) = P2280778315708017815.a (m + 3) + P2280778315708017815.a (m + 1) - P2280778315708017815.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by simp)
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    have l1 : m + 3 < m + 4 := by omega
    have l3 : m + 1 < m + 4 := by omega
    have l4 : m < m + 4 := by omega
    simpa [P2280778315708017815.a, e1, e3, e4, l1, l3, l4] using h
  have hf3 : P9813676438945497747.f1 3 = 1 := by
    have h := hfstep 0
    simpa [hf1, hf2] using h
  have hf4 : P9813676438945497747.f1 4 = 5 := by
    have h := hfstep 1
    simpa [hf2, hf3] using h
  have hf5 : P9813676438945497747.f1 5 = 1 := by
    have h := hfstep 2
    simpa [hf3, hf4] using h
  have hf6 : P9813676438945497747.f1 6 = 1 := by
    have h := hfstep 3
    simpa [hf4, hf5] using h
  have hshift3 : ∀ n : ℕ, P9813676438945497747.f1 (n + 4) = P9813676438945497747.f1 (n + 1) ∧ P9813676438945497747.f1 (n + 5) = P9813676438945497747.f1 (n + 2) ∧ P9813676438945497747.f1 (n + 6) = P9813676438945497747.f1 (n + 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [hf1, hf2, hf3, hf4, hf5, hf6]
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · show P9813676438945497747.f1 (n + 5) = P9813676438945497747.f1 (n + 2)
        exact ih2
      · show P9813676438945497747.f1 (n + 6) = P9813676438945497747.f1 (n + 3)
        exact ih3
      · show P9813676438945497747.f1 (n + 7) = P9813676438945497747.f1 (n + 4)
        have h1 := hfstep (n + 4)
        have h2 := hfstep (n + 1)
        simp only [show n + 4 + 3 = n + 7 by omega, show n + 4 + 2 = n + 6 by omega, show n + 4 + 1 = n + 5 by omega, show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h1 h2
        rw [h1, h2, ih3, ih2]
  have hshift : ∀ n : ℕ, P9813676438945497747.f1 (n + 4) = P9813676438945497747.f1 (n + 1) := fun n => (hshift3 n).1
  have hsum_eq : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P9813676438945497747.f1 j) = P2280778315708017815.a n ∧ (∑ j ∈ Finset.range (n + 2), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 1) ∧ (∑ j ∈ Finset.range (n + 3), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 2) ∧ (∑ j ∈ Finset.range (n + 4), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (∑ j ∈ Finset.range (n + 2), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 1)
        exact ih2
      · show (∑ j ∈ Finset.range (n + 3), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 2)
        exact ih3
      · show (∑ j ∈ Finset.range (n + 4), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 3)
        exact ih4
      · show (∑ j ∈ Finset.range (n + 5), P9813676438945497747.f1 j) = P2280778315708017815.a (n + 4)
        have hS : (∑ j ∈ Finset.range (n + 5), P9813676438945497747.f1 j) = (∑ j ∈ Finset.range (n + 4), P9813676438945497747.f1 j) + P9813676438945497747.f1 (n + 4) := by
          have e : n + 5 = (n + 4) + 1 := by omega
          rw [e, Finset.sum_range_succ]
        have hSn1 : (∑ j ∈ Finset.range (n + 2), P9813676438945497747.f1 j) = (∑ j ∈ Finset.range (n + 1), P9813676438945497747.f1 j) + P9813676438945497747.f1 (n + 1) := by
          have e : n + 2 = (n + 1) + 1 := by omega
          rw [e, Finset.sum_range_succ]
        have hf_eq : P9813676438945497747.f1 (n + 4) = P2280778315708017815.a (n + 1) - P2280778315708017815.a n := by
          rw [hshift n, ← ih2, ← ih1, hSn1]
          ring
        rw [hS, ih4, hbstep n, hf_eq]
        ring
  have hfirst : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P9813676438945497747.f1 j) = P2280778315708017815.a n := fun n => (hsum_eq n).1
  intro n
  have hA : A047320 (n + 1) = P2280778315708017815.a n := by simp [A047320]
  rw [hA]
  simp only [A047320.P9813676438945497747.a, SequenceMachineLib.memo_apply]
  exact hfirst n

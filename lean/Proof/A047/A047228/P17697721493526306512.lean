import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-3))²]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047228.P17697721493526306512.correct : A047228.P17697721493526306512.Spec := by
  have hFrec : ∀ n, 4 ≤ n → P17697721493526306512.f1 n = (2 - P17697721493526306512.f1 (n - 3)) ^ 2 := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 1, 1, 4] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := n) (by simp; omega)
    simpa [P17697721493526306512.f1, hlt] using h
  have hBrec : ∀ n, 4 ≤ n → A047228.P104193079783604670.a n = A047228.P104193079783604670.a (n - 1) + A047228.P104193079783604670.a (n - 3) - A047228.P104193079783604670.a (n - 4) := by
    intro n hn
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 3, 4, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simp; omega)
    simpa [A047228.P104193079783604670.a, hlt1, hlt3, hlt4] using h
  have hF0 : P17697721493526306512.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 1, 1, 4] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 0) (by simp)
    simpa [P17697721493526306512.f1] using h
  have hF1 : P17697721493526306512.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 1, 1, 4] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 1) (by simp)
    simpa [P17697721493526306512.f1] using h
  have hF2 : P17697721493526306512.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 1, 1, 4] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 2) (by simp)
    simpa [P17697721493526306512.f1] using h
  have hF3 : P17697721493526306512.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 1, 1, 4] (fun n f1 => (2 - f1 (n - 3)) ^ 2) (n := 3) (by simp)
    simpa [P17697721493526306512.f1] using h
  have hB0 : A047228.P104193079783604670.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047228.P104193079783604670.a] using h
  have hB1 : A047228.P104193079783604670.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047228.P104193079783604670.a] using h
  have hB2 : A047228.P104193079783604670.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047228.P104193079783604670.a] using h
  have hB3 : A047228.P104193079783604670.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3, 4, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047228.P104193079783604670.a] using h
  have hF14 : ∀ k, 1 ≤ k → P17697721493526306512.f1 k = 1 ∨ P17697721493526306512.f1 k = 4 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH hk
    by_cases hk4 : k < 4
    · interval_cases k
      · left; exact hF1
      · left; exact hF2
      · right; exact hF3
    · have hk4' : 4 ≤ k := by omega
      rw [hFrec k hk4']
      have hIH := IH (k - 3) (by omega) (by omega)
      rcases hIH with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
  have hFper : ∀ k, 1 ≤ k → P17697721493526306512.f1 (k + 3) = P17697721493526306512.f1 k := by
    intro k hk
    have h14 := hF14 k hk
    have hrec := hFrec (k + 3) (by omega)
    have e : k + 3 - 3 = k := by omega
    rw [e] at hrec
    rcases h14 with h | h
    · rw [hrec, h]; norm_num
    · rw [hrec, h]; norm_num
  have hmain : ∀ n, A047228.P104193079783604670.a n = ∑ j ∈ Finset.range (n + 1), P17697721493526306512.f1 j := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn4 : n < 4
    · interval_cases n <;> norm_num [Finset.sum_range_succ, hF0, hF1, hF2, hF3, hB0, hB1, hB2, hB3]
    · have hn4' : 4 ≤ n := by omega
      have h1 := IH (n - 1) (by omega)
      have e1 : n - 1 + 1 = n := by omega
      rw [e1] at h1
      have h3 := IH (n - 3) (by omega)
      have e3 : n - 3 + 1 = n - 2 := by omega
      rw [e3] at h3
      have h4 := IH (n - 4) (by omega)
      have e4 : n - 4 + 1 = n - 3 := by omega
      rw [e4] at h4
      have hdecomp3 : (∑ j ∈ Finset.range (n - 2), P17697721493526306512.f1 j) = (∑ j ∈ Finset.range (n - 3), P17697721493526306512.f1 j) + P17697721493526306512.f1 (n - 3) := by
        have e : n - 2 = (n - 3) + 1 := by omega
        rw [e, Finset.sum_range_succ]
      have hFn : P17697721493526306512.f1 n = P17697721493526306512.f1 (n - 3) := by
        have hper := hFper (n - 3) (by omega)
        have e : n - 3 + 3 = n := by omega
        rw [e] at hper
        exact hper
      rw [hBrec n hn4', Finset.sum_range_succ, ← h1, hFn]
      linarith [h3, h4, hdecomp3]
  intro n
  simp only [A047228.P17697721493526306512.a, A047228, SequenceMachineLib.memo_apply]
  have e : n + 1 - 1 = n := by omega
  rw [e]
  exact (hmain n).symm

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/(5-a(n-3))]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047228.P5196425421359872254.correct : A047228.P5196425421359872254.Spec := by
  intro n
  have hf0 : P5196425421359872254.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 4] : List ℚ)
      (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 0) (by decide)
    simpa [P5196425421359872254.f1] using h
  have hf1 : P5196425421359872254.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 4] : List ℚ)
      (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 1) (by decide)
    simpa [P5196425421359872254.f1] using h
  have hf2 : P5196425421359872254.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 4] : List ℚ)
      (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 2) (by decide)
    simpa [P5196425421359872254.f1] using h
  have hf3 : P5196425421359872254.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 4] : List ℚ)
      (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 3) (by decide)
    simpa [P5196425421359872254.f1] using h
  have hf_step : ∀ k, 4 ≤ k → P5196425421359872254.f1 k =
      4 / (5 - P5196425421359872254.f1 (k - 3)) := by
    intro k hk
    have hk3 : k - 3 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([2, 1, 1, 4] : List ℚ)
      (fun n f1 => 4 / (5 - f1 (n - 3))) (n := k) (by simpa using hk)
    simpa [P5196425421359872254.f1, hk3] using h
  have hf_val : ∀ k, 1 ≤ k → P5196425421359872254.f1 k = 1 ∨
      P5196425421359872254.f1 k = 4 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih hk
    by_cases hk4 : k < 4
    · interval_cases k <;> simp [hf1, hf2, hf3]
    · have hstep := hf_step k (by omega)
      have hprev := ih (k - 3) (by omega) (by omega)
      rcases hprev with h | h
      · left
        rw [hstep, h]
        norm_num
      · right
        rw [hstep, h]
        norm_num
  have hf_period : ∀ m, 1 ≤ m → P5196425421359872254.f1 (m + 3) =
      P5196425421359872254.f1 m := by
    intro m hm
    have hstep := hf_step (m + 3) (by omega)
    have hsub : m + 3 - 3 = m := by omega
    rw [hsub] at hstep
    rcases hf_val m hm with h | h
    · rw [hstep, h]
      norm_num
    · rw [hstep, h]
      norm_num
  have hb0 : A047228.P104193079783604670.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047228.P104193079783604670.a] using h
  have hb1 : A047228.P104193079783604670.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047228.P104193079783604670.a] using h
  have hb2 : A047228.P104193079783604670.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047228.P104193079783604670.a] using h
  have hb3 : A047228.P104193079783604670.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047228.P104193079783604670.a] using h
  have hb_step : ∀ k, 4 ≤ k → A047228.P104193079783604670.a k =
      A047228.P104193079783604670.a (k - 1) +
      A047228.P104193079783604670.a (k - 3) -
      A047228.P104193079783604670.a (k - 4) := by
    intro k hk
    have hk1 : k - 1 < k := by omega
    have hk3 : k - 3 < k := by omega
    have hk4 : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    simpa [A047228.P104193079783604670.a, hk1, hk3, hk4] using h
  have hmain : ∀ n, (∑ j ∈ Finset.range (n + 1), P5196425421359872254.f1 j) =
      (A047228.P104193079783604670.a n : ℚ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · interval_cases n <;> norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ih3 := ih (m + 3) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hbrec := hb_step (m + 4) (by omega)
      have e1 : m + 4 - 1 = m + 3 := by omega
      have e3 : m + 4 - 3 = m + 1 := by omega
      have e4 : m + 4 - 4 = m := by omega
      rw [e1, e3, e4] at hbrec
      have hsum4 : (∑ j ∈ Finset.range (m + 4 + 1), P5196425421359872254.f1 j) =
          (∑ j ∈ Finset.range (m + 3 + 1), P5196425421359872254.f1 j) +
          P5196425421359872254.f1 (m + 4) := by
        rw [Finset.sum_range_succ]
      have hsum1 : (∑ j ∈ Finset.range (m + 1 + 1), P5196425421359872254.f1 j) =
          (∑ j ∈ Finset.range (m + 1), P5196425421359872254.f1 j) +
          P5196425421359872254.f1 (m + 1) := by
        rw [Finset.sum_range_succ]
      have hper : P5196425421359872254.f1 (m + 4) =
          P5196425421359872254.f1 (m + 1) := by
        have h := hf_period (m + 1) (by omega)
        have e : m + 1 + 3 = m + 4 := by omega
        rw [e] at h
        exact h
      rw [hsum4, hbrec]
      push_cast
      rw [hper, ← ih3, ← ih1, ← ih0, hsum1]
      ring
  simpa [P5196425421359872254.a, A047228] using hmain n

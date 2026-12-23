import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[3/a(n-1)])` with `a(0)=0, a(1)=2` -/
theorem A047371.P13507014421842351323.correct : A047371.P13507014421842351323.Spec := by
  intro n
  have hf0 : P13507014421842351323.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℚ), 2]
      (fun n f1 => 3 / f1 (n - 1)) (n := 0) (by decide)
    simpa [P13507014421842351323.f1] using h
  have hf1 : P13507014421842351323.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℚ), 2]
      (fun n f1 => 3 / f1 (n - 1)) (n := 1) (by decide)
    simpa [P13507014421842351323.f1] using h
  have hf_succ2 : ∀ k, P13507014421842351323.f1 (k + 2) =
      3 / P13507014421842351323.f1 (k + 1) := by
    intro k
    have h := SequenceMachineLib.rec_of_le [(0 : ℚ), 2]
      (fun n f1 => 3 / f1 (n - 1)) (n := k + 2) (Nat.le_add_left 2 k)
    simpa [P13507014421842351323.f1, show k + 2 - 1 = k + 1 by omega,
      show k + 1 < k + 2 by omega] using h
  have hf_pair : ∀ k, P13507014421842351323.f1 (2 * k + 1) = 2 ∧
      P13507014421842351323.f1 (2 * k + 2) = 3 / 2 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hf1
      · simpa [hf1] using hf_succ2 0
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have step1 : P13507014421842351323.f1 (2 * k + 3) = 2 := by
        have h := hf_succ2 (2 * k + 1)
        rw [show 2 * k + 1 + 2 = 2 * k + 3 by ring,
          show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih2] at h
        norm_num at h
        exact h
      constructor
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
        exact step1
      · have h := hf_succ2 (2 * k + 2)
        rw [show 2 * k + 2 + 2 = 2 * k + 4 by ring,
          show 2 * k + 2 + 1 = 2 * k + 3 by ring, step1] at h
        rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring]
        exact h
  have hf2 : P13507014421842351323.f1 2 = 3 / 2 := by
    simpa using (hf_pair 0).2
  have hf3 : P13507014421842351323.f1 3 = 2 := by
    simpa using (hf_pair 1).1
  have hf4 : P13507014421842351323.f1 4 = 3 / 2 := by
    simpa using (hf_pair 1).2
  have hsum : ∀ k,
      (∑ j ∈ Finset.range (2 * k + 1), P13507014421842351323.f1 j =
        7 * (k : ℚ) / 2) ∧
      (∑ j ∈ Finset.range (2 * k + 2), P13507014421842351323.f1 j =
        7 * (k : ℚ) / 2 + 2) := by
    intro k
    induction k with
    | zero =>
      constructor <;>
        norm_num [Finset.sum_range_succ, hf0, hf1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hf3' : P13507014421842351323.f1 (2 * k + 3) = 2 := by
        have h := (hf_pair (k + 1)).1
        rwa [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h
      have hfirst : ∑ j ∈ Finset.range (2 * k + 3),
          P13507014421842351323.f1 j = 7 * (((k + 1 : ℕ) : ℚ)) / 2 := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring,
          Finset.sum_range_succ, ih2, (hf_pair k).2]
        push_cast
        ring
      constructor
      · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
        exact hfirst
      · rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring,
          Finset.sum_range_succ, hfirst, hf3']
  have hb0 : A047371.P266571998249854504.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 5, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb1 : A047371.P266571998249854504.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 5, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb2 : A047371.P266571998249854504.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 5, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb3 : A047371.P266571998249854504.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 5, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hb4 : A047371.P266571998249854504.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 2, 3, 5, 7]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047371.P266571998249854504.a] using h
  have hmain : ∀ n, A047371.P266571998249854504.a n =
      ⌊∑ j ∈ Finset.range (n + 1), P13507014421842351323.f1 j⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4,
            hb0, hb1, hb2, hb3, hb4]
      · push_neg at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hb_rec : A047371.P266571998249854504.a (m + 5) =
            A047371.P266571998249854504.a (m + 4) +
              A047371.P266571998249854504.a (m + 1) -
              A047371.P266571998249854504.a m := by
          have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 3, 5, 7]
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
            (n := m + 5) (Nat.le_add_left 5 m)
          simpa [A047371.P266571998249854504.a,
            show m + 5 - 1 = m + 4 by omega,
            show m + 5 - 4 = m + 1 by omega,
            show m + 5 - 5 = m by omega,
            show m + 4 < m + 5 by omega,
            show m + 1 < m + 5 by omega,
            show m < m + 5 by omega] using h
        have ih4 := ih (m + 4) (by omega)
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        rw [hb_rec, ih4, ih1, ih0]
        have h7 : ∀ x : ℚ, ⌊x + 7⌋ = ⌊x⌋ + 7 := by
          intro x
          have hcast : (7 : ℚ) = ((7 : ℤ) : ℚ) := by norm_num
          rw [hcast]
          simp
        obtain ⟨k, hk | hk⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 :=
          ⟨m / 2, by omega⟩
        · have hS4 : (∑ j ∈ Finset.range (m + 4 + 1),
              P13507014421842351323.f1 j) =
              (∑ j ∈ Finset.range (m + 1), P13507014421842351323.f1 j) + 7 := by
            rw [hk, show 2 * k + 4 + 1 = 2 * (k + 2) + 1 by ring,
              (hsum (k + 2)).1, (hsum k).1]
            push_cast
            ring
          have hS5 : (∑ j ∈ Finset.range (m + 5 + 1),
              P13507014421842351323.f1 j) =
              (∑ j ∈ Finset.range (m + 1 + 1), P13507014421842351323.f1 j) + 7 := by
            rw [hk, show 2 * k + 5 + 1 = 2 * (k + 2) + 2 by ring,
              (hsum (k + 2)).2, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
              (hsum k).2]
            push_cast
            ring
          rw [hS4, hS5]
          simp only [h7]
          ring
        · have hS4 : (∑ j ∈ Finset.range (m + 4 + 1),
              P13507014421842351323.f1 j) =
              (∑ j ∈ Finset.range (m + 1), P13507014421842351323.f1 j) + 7 := by
            rw [hk, show 2 * k + 1 + 4 + 1 = 2 * (k + 2) + 2 by ring,
              (hsum (k + 2)).2, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
              (hsum k).2]
            push_cast
            ring
          have hS5 : (∑ j ∈ Finset.range (m + 5 + 1),
              P13507014421842351323.f1 j) =
              (∑ j ∈ Finset.range (m + 1 + 1), P13507014421842351323.f1 j) + 7 := by
            rw [hk, show 2 * k + 1 + 5 + 1 = 2 * (k + 3) + 1 by ring,
              (hsum (k + 3)).1, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring,
              (hsum (k + 1)).1]
            push_cast
            ring
          rw [hS4, hS5]
          simp only [h7]
          ring
  simp only [P13507014421842351323.a, A047371, SequenceMachineLib.memo_apply]
  exact (hmain n).symm

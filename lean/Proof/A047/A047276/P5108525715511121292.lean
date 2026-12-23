import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, and(1, n))]+n` -/
theorem A047276.P5108525715511121292.correct : A047276.P5108525715511121292.Spec := by
  intro n
  have hland_even : ∀ t : ℕ, Nat.land 1 (2 * t) = 0 := by
    intro t
    have hmod : (2 * t) % 2 = 0 := by omega
    simp [hmod]
  have hland_odd : ∀ t : ℕ, Nat.land 1 (2 * t + 1) = 1 := by
    intro t
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    simp [hmod]
  have hlor_zero : Nat.lor 2 0 = 2 := by decide
  have hlor_one : Nat.lor 2 1 = 3 := by decide
  have hf_even : ∀ t : ℕ, P5108525715511121292.f1 (2 * t) = 2 := by
    intro t
    simp only [P5108525715511121292.f1, SequenceMachineLib.memo_apply, hland_even t, hlor_zero]
  have hf_odd : ∀ t : ℕ, P5108525715511121292.f1 (2 * t + 1) = 3 := by
    intro t
    simp only [P5108525715511121292.f1, SequenceMachineLib.memo_apply, hland_odd t, hlor_one]
  have ha_succ : ∀ k : ℕ, P5108525715511121292.a (k + 1)
      = P5108525715511121292.a k + P5108525715511121292.f1 (k + 1) + 1 := by
    intro k
    simp only [P5108525715511121292.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have hf0 : P5108525715511121292.f1 0 = 2 := by
    simpa using hf_even 0
  have ha0 : P5108525715511121292.a 0 = 2 := by
    simp [P5108525715511121292.a, hf0]
  have ha1 : P5108525715511121292.a 1 = 6 := by
    have h := ha_succ 0
    rw [ha0] at h
    have hf1 : P5108525715511121292.f1 1 = 3 := by
      simpa using hf_odd 0
    rw [hf1] at h
    norm_num at h
    exact h
  have hS_pair : ∀ t : ℕ, P5108525715511121292.a (2 * t) = 7 * t + 2
      ∧ P5108525715511121292.a (2 * t + 1) = 7 * t + 6 := by
    intro t
    induction t with
    | zero =>
      constructor
      · simpa using ha0
      · simpa using ha1
    | succ t ih =>
      have heven : P5108525715511121292.a (2 * (t + 1)) = 7 * (t + 1) + 2 := by
        have h := ha_succ (2 * t + 1)
        have e : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
        rw [e, hf_even (t + 1), ih.2] at h
        rw [h]
        ring
      have hodd : P5108525715511121292.a (2 * (t + 1) + 1) = 7 * (t + 1) + 6 := by
        have h := ha_succ (2 * (t + 1))
        rw [hf_odd (t + 1), heven] at h
        rw [h]
      exact ⟨heven, hodd⟩
  have hB0 : A047276.P16660168488954150378.a 0 = 2 := by
    simp only [A047276.P16660168488954150378.a]
    rw [SequenceMachineLib.rec_of_lt ([2] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) Nat.zero_lt_one]
    simp
  have hB_rec : ∀ k : ℕ, A047276.P16660168488954150378.a (k + 1)
      = (7 * ((k + 1) + 1) : ℤ) - A047276.P16660168488954150378.a k - 6 := by
    intro k
    simp only [A047276.P16660168488954150378.a]
    rw [SequenceMachineLib.rec_of_le ([2] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (Nat.le_add_left 1 k)]
    simp
  have hB_pair : ∀ t : ℕ, A047276.P16660168488954150378.a (2 * t) = 7 * (t : ℤ) + 2
      ∧ A047276.P16660168488954150378.a (2 * t + 1) = 7 * (t : ℤ) + 6 := by
    intro t
    induction t with
    | zero =>
      constructor
      · simpa using hB0
      · have h := hB_rec 0
        rw [hB0] at h
        norm_num at h
        simpa using h
    | succ t ih =>
      have heven : A047276.P16660168488954150378.a (2 * (t + 1)) = 7 * ((t + 1 : ℕ) : ℤ) + 2 := by
        have h := hB_rec (2 * t + 1)
        have e : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
        rw [e, ih.2] at h
        rw [h]
        push_cast
        ring
      have hodd : A047276.P16660168488954150378.a (2 * (t + 1) + 1) = 7 * ((t + 1 : ℕ) : ℤ) + 6 := by
        have h := hB_rec (2 * (t + 1))
        rw [heven] at h
        rw [h]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hR : A047276 (n + 1) = A047276.P16660168488954150378.a n := by
    simp only [A047276, Nat.add_sub_cancel]
  by_cases hn : n % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2 * t := ⟨n / 2, by omega⟩
    rw [hR, (hB_pair t).1, (hS_pair t).1]
    push_cast <;> ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    rw [hR, (hB_pair t).2, (hS_pair t).2]
    push_cast <;> ring

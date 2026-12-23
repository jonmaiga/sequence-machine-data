import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, n)+3]-1` -/
theorem A047276.P14912917026299768496.correct : A047276.P14912917026299768496.Spec := by
  intro n
  have hf_even : ∀ k, P14912917026299768496.f1 (2 * k) = 3 := by
    intro k
    have h : Nat.land 1 (2 * k) = 0 := by simp
    simp [P14912917026299768496.f1, h]
  have hf_odd : ∀ k, P14912917026299768496.f1 (2 * k + 1) = 4 := by
    intro k
    have h : Nat.land 1 (2 * k + 1) = 1 := by simp
    simp [P14912917026299768496.f1, h]
  have hstep : ∀ m, P14912917026299768496.a (m + 1)
      = P14912917026299768496.a m + (P14912917026299768496.f1 (m + 1) : ℤ) := by
    intro m
    have hsum : (∑ j ∈ Finset.range (m + 1 + 1), P14912917026299768496.f1 j)
        = (∑ j ∈ Finset.range (m + 1), P14912917026299768496.f1 j)
          + P14912917026299768496.f1 (m + 1) :=
      Finset.sum_range_succ _ _
    simp only [P14912917026299768496.a, SequenceMachineLib.memo_apply]
    rw [hsum]
    push_cast
    ring
  have ha0 : P14912917026299768496.a 0 = 2 := by
    simp [P14912917026299768496.a, P14912917026299768496.f1]
  have hclosed : ∀ k, P14912917026299768496.a (2 * k) = 7 * (k : ℤ) + 2
      ∧ P14912917026299768496.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using ha0
      · have h1 := hstep 0
        have hf1 : P14912917026299768496.f1 1 = 4 := by simpa using hf_odd 0
        simpa [ha0, hf1] using h1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P14912917026299768496.a (2 * (k + 1))
          = 7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have hf : P14912917026299768496.f1 ((2 * k + 1) + 1) = 3 := by
          have e2 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
          rw [e2]
          exact hf_even (k + 1)
        rw [e, hstep (2 * k + 1), ih1, hf]
        push_cast
        ring
      have hodd : P14912917026299768496.a (2 * (k + 1) + 1)
          = 7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hstep (2 * (k + 1)), heven, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hB0 : P16660168488954150378.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    simpa [P16660168488954150378.a] using h
  have hBrec : ∀ m, 1 ≤ m → P16660168488954150378.a m
      = 7 * ((m : ℤ) + 1) - P16660168488954150378.a (m - 1) - 6 := by
    intro m hm
    have hlen : ([(2 : ℤ)]).length ≤ m := by simpa using hm
    have hlt : m - 1 < m := by omega
    have hrec := SequenceMachineLib.rec_of_le [(2 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) hlen
    simp only [P16660168488954150378.a]
    rw [hrec]
    simp [hlt] <;> push_cast <;> ring
  have hB1 : P16660168488954150378.a 1 = 6 := by
    have h := hBrec 1 (by omega)
    norm_num [hB0] at h
    exact h
  have hBclosed : ∀ k, P16660168488954150378.a (2 * k) = 7 * (k : ℤ) + 2
      ∧ P16660168488954150378.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P16660168488954150378.a (2 * (k + 1))
          = 7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hBrec (2 * (k + 1)) (by omega)]
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih1]
        push_cast
        ring
      have hodd : P16660168488954150378.a (2 * (k + 1) + 1)
          = 7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [hBrec (2 * (k + 1) + 1) (by omega)]
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, heven]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · have hR : A047276 (2 * k + 1) = P16660168488954150378.a (2 * k) := by
      simp [A047276]
    rw [hR, (hclosed k).1, (hBclosed k).1]
  · have hR : A047276 (2 * k + 1 + 1) = P16660168488954150378.a (2 * k + 1) := by
      simp [A047276]
    rw [hR, (hclosed k).2, (hBclosed k).2]

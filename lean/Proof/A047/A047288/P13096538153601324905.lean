import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(and(1, n)-2)²]+n` -/
theorem A047288.P13096538153601324905.correct : A047288.P13096538153601324905.Spec := by
  unfold P13096538153601324905.Spec
  intro n
  have hland : ∀ m, Nat.land 1 m = m % 2 := by
    intro m
    simp
  have hf_even : ∀ k, P13096538153601324905.f1 (2 * k) = 4 := by
    intro k
    have h0 : Nat.land 1 (2 * k) = 0 := by
      rw [hland]
      omega
    simp [P13096538153601324905.f1, h0]
  have hf_odd : ∀ k, P13096538153601324905.f1 (2 * k + 1) = 1 := by
    intro k
    have h1 : Nat.land 1 (2 * k + 1) = 1 := by
      rw [hland]
      omega
    simp [P13096538153601324905.f1, h1]
  have hS_even : ∀ k, (∑ j ∈ Finset.range (2 * k + 1), P13096538153601324905.f1 j) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero => simp [hf_even 0]
    | succ k ih =>
      have hf1 : P13096538153601324905.f1 ((2 * k + 1) + 1) = 4 := by
        rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring]
        exact hf_even (k + 1)
      calc (∑ j ∈ Finset.range (2 * (k + 1) + 1), P13096538153601324905.f1 j)
          = (∑ j ∈ Finset.range (2 * k + 1), P13096538153601324905.f1 j) + P13096538153601324905.f1 (2 * k + 1) + P13096538153601324905.f1 ((2 * k + 1) + 1) := by
            rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
        _ = 5 * ((k + 1 : ℕ) : ℤ) + 4 := by
            rw [ih, hf_odd k, hf1]
            push_cast
            ring
  have hS_odd : ∀ k, (∑ j ∈ Finset.range (2 * k + 2), P13096538153601324905.f1 j) = 5 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ, hf_even 0, hf_odd 0]
    | succ k ih =>
      have hf1 : P13096538153601324905.f1 (2 * k + 2) = 4 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring]
        exact hf_even (k + 1)
      have hf2 : P13096538153601324905.f1 ((2 * k + 2) + 1) = 1 := by
        rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by ring]
        exact hf_odd (k + 1)
      calc (∑ j ∈ Finset.range (2 * (k + 1) + 2), P13096538153601324905.f1 j)
          = (∑ j ∈ Finset.range (2 * k + 2), P13096538153601324905.f1 j) + P13096538153601324905.f1 (2 * k + 2) + P13096538153601324905.f1 ((2 * k + 2) + 1) := by
            rw [show 2 * (k + 1) + 2 = ((2 * k + 2) + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
        _ = 5 * ((k + 1 : ℕ) : ℤ) + 5 := by
            rw [ih, hf1, hf2]
            push_cast
            ring
  have ha_even : ∀ k, P13096538153601324905.a (2 * k) = 7 * (k : ℤ) + 4 := by
    intro k
    simp only [P13096538153601324905.a, SequenceMachineLib.memo_apply]
    rw [hS_even k]
    push_cast
    ring
  have ha_odd : ∀ k, P13096538153601324905.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    simp only [P13096538153601324905.a, SequenceMachineLib.memo_apply]
    rw [hS_odd k]
    push_cast
    ring
  have hb_zero : A047288.P5430313875407042524.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (n := 0) [(4 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (by simp)
    unfold A047288.P5430313875407042524.a
    simpa using h
  have hb_step : ∀ m, 1 ≤ m → A047288.P5430313875407042524.a m = (7 * (m + 1) : ℤ) - A047288.P5430313875407042524.a (m - 1) - 4 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have h := SequenceMachineLib.rec_of_le (n := m) [(4 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (by simpa using hm)
    simp only [if_pos hlt] at h
    exact h
  have hb_one : A047288.P5430313875407042524.a 1 = 6 := by
    have h := hb_step 1 (by norm_num)
    simpa [hb_zero] using h
  have hb_all : ∀ k, A047288.P5430313875407042524.a (2 * k) = 7 * (k : ℤ) + 4 ∧ A047288.P5430313875407042524.a (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb_zero
      · simpa using hb_one
    | succ k ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have even_succ : A047288.P5430313875407042524.a (2 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) + 4 := by
        have h := hb_step (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ih_odd] at h
        rw [h]
        push_cast
        ring
      have odd_succ : A047288.P5430313875407042524.a (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        have h := hb_step (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, even_succ] at h
        rw [h]
        push_cast
        ring
      exact ⟨even_succ, odd_succ⟩
  have hR : A047288 (n + 1) = A047288.P5430313875407042524.a n := by
    simp [A047288]
  rw [hR]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    rw [hk]
    have e : k + k = 2 * k := by ring
    rw [e, ha_even k, (hb_all k).1]
  · obtain ⟨k, hk⟩ := hn
    rw [hk, ha_odd k, (hb_all k).2]

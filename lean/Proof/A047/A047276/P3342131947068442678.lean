import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, n)²+2]+n` -/
theorem A047276.P3342131947068442678.correct : A047276.P3342131947068442678.Spec := by
  intro n
  have hB0 : A047276.P16660168488954150378.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    simpa [A047276.P16660168488954150378.a] using h
  have hBsucc : ∀ m : ℕ, A047276.P16660168488954150378.a (m + 1)
      = 7 * ((m : ℤ) + 1) + 1 - A047276.P16660168488954150378.a m := by
    intro m
    have hm : m < m + 1 := by omega
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ) (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := m + 1) (by simp)
    unfold A047276.P16660168488954150378.a
    rw [h]
    simp only [Nat.add_sub_cancel, hm, if_true]
    push_cast
    ring
  have hBtwo : ∀ m : ℕ, A047276.P16660168488954150378.a (m + 1 + 1)
      = A047276.P16660168488954150378.a m + 7 := by
    intro m
    rw [hBsucc (m + 1), hBsucc m]
    push_cast
    ring
  have ha_succ : ∀ m : ℕ, P3342131947068442678.a (m + 1)
      = P3342131947068442678.a m + P3342131947068442678.f1 (m + 1) + 1 := by
    intro m
    simp only [P3342131947068442678.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    ring
  have ha_two : ∀ m : ℕ, P3342131947068442678.a (m + 1 + 1)
      = P3342131947068442678.a m + 7 := by
    intro m
    have hland : ∀ j : ℕ, Nat.land 1 j = j % 2 := by
      intro j
      simp
    have hfsum : P3342131947068442678.f1 (m + 1) + P3342131947068442678.f1 (m + 1 + 1) = 5 := by
      simp only [P3342131947068442678.f1, SequenceMachineLib.memo_apply, hland]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
      · have h2 : (m + 1 + 1) % 2 = 1 := by omega
        norm_num [h, h2]
      · have h2 : (m + 1 + 1) % 2 = 0 := by omega
        norm_num [h, h2]
    rw [ha_succ (m + 1), ha_succ m]
    omega
  have ha0 : (P3342131947068442678.a 0 : ℤ) = 2 := by
    simp [P3342131947068442678.a, P3342131947068442678.f1]
  have ha1 : (P3342131947068442678.a 1 : ℤ) = 6 := by
    simp [P3342131947068442678.a, P3342131947068442678.f1, Finset.sum_range_succ]
  have hB1 : A047276.P16660168488954150378.a 1 = 6 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hBsucc 0, hB0]
    norm_num
  have hpair : ∀ k : ℕ, (P3342131947068442678.a k : ℤ)
      = A047276.P16660168488954150378.a k ∧ (P3342131947068442678.a (k + 1) : ℤ)
      = A047276.P16660168488954150378.a (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨ha0.trans hB0.symm, ha1.trans hB1.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [ha_two k, hBtwo k]
      push_cast
      rw [ih.1]
  have hAeq : ∀ m : ℕ, A047276 (m + 1) = A047276.P16660168488954150378.a m := by
    intro m
    simp [A047276]
  rw [hAeq n]
  exact (hpair n).1

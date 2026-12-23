import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-n%2]-3` -/
theorem A047215.P3555581468081157004.correct : A047215.P3555581468081157004.Spec := by
  unfold P3555581468081157004.Spec
  intro n
  have hstep : ∀ m : ℕ, P3555581468081157004.a (m + 1) =
      P3555581468081157004.a m + P3555581468081157004.f1 (m + 1) := by
    intro m
    simp only [P3555581468081157004.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hf_even_val : ∀ m : ℕ, m % 2 = 0 → P3555581468081157004.f1 m = 3 := by
    intro m hm
    simp only [P3555581468081157004.f1, SequenceMachineLib.memo_apply, hm]
    norm_num
  have hf_odd_val : ∀ m : ℕ, m % 2 = 1 → P3555581468081157004.f1 m = 2 := by
    intro m hm
    simp only [P3555581468081157004.f1, SequenceMachineLib.memo_apply, hm]
    norm_num
  have hpair : ∀ k : ℕ, P3555581468081157004.a (2 * k) = 5 * (k : ℤ) ∧
      P3555581468081157004.a (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero =>
      have h0 : P3555581468081157004.a 0 = 0 := by
        simp only [P3555581468081157004.a, P3555581468081157004.f1,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          Finset.sum_range_zero]
        norm_num
      have h1 : P3555581468081157004.a 1 = 2 := by
        simp only [P3555581468081157004.a, P3555581468081157004.f1,
          SequenceMachineLib.memo_apply, Finset.sum_range_succ,
          Finset.sum_range_zero]
        norm_num
      refine ⟨?_, ?_⟩
      · show P3555581468081157004.a 0 = 5 * ((0 : ℕ) : ℤ)
        rw [h0]
        norm_num
      · show P3555581468081157004.a 1 = 5 * ((0 : ℕ) : ℤ) + 2
        rw [h1]
        norm_num
    | succ k ih =>
      have heven : P3555581468081157004.a (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hstep (2 * k + 1), ih.2,
          hf_even_val ((2 * k + 1) + 1) (by omega)]
        push_cast
        ring
      refine ⟨heven, ?_⟩
      rw [hstep (2 * (k + 1)), heven, hf_odd_val (2 * (k + 1) + 1) (by omega)]
  have hfloor_even : ∀ k : ℕ, A047215 (2 * k) = 5 * (k : ℤ) := by
    intro k
    simp only [A047215, A047215.P13086733239284223739.a,
      SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor_odd : ∀ k : ℕ, A047215 (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    simp only [A047215, A047215.P13086733239284223739.a,
      SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with h | h
  · rw [h, (hpair (n / 2)).1, hfloor_even (n / 2)]
  · rw [h, (hpair (n / 2)).2, hfloor_odd (n / 2)]

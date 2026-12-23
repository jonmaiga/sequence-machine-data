import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-n%2]-1` -/
theorem A047211.P10193689392560884230.correct : A047211.P10193689392560884230.Spec := by
  unfold P10193689392560884230.Spec
  intro n
  have hstep : ∀ k : ℕ, P10193689392560884230.a (k + 1) =
      P10193689392560884230.a k + P10193689392560884230.f1 (k + 1) := by
    intro k
    simp only [P10193689392560884230.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hf_even : ∀ m : ℕ, P10193689392560884230.f1 ((2 * m + 1) + 1) = 3 := by
    intro m
    have h : ((2 * m + 1) + 1) % 2 = 0 := by omega
    simp only [P10193689392560884230.f1, SequenceMachineLib.memo_apply, h]
    norm_num
  have hf_odd : ∀ m : ℕ, P10193689392560884230.f1 (2 * (m + 1) + 1) = 2 := by
    intro m
    have h : (2 * (m + 1) + 1) % 2 = 1 := by omega
    simp only [P10193689392560884230.f1, SequenceMachineLib.memo_apply, h]
    norm_num
  have key : ∀ m : ℕ,
      P10193689392560884230.a (2 * m) = 5 * (m : ℤ) + 2 ∧
      P10193689392560884230.a (2 * m + 1) = 5 * (m : ℤ) + 4 := by
    intro m
    induction m with
    | zero =>
      have h0 : P10193689392560884230.a 0 = 2 := by
        simp [P10193689392560884230.a, P10193689392560884230.f1]
      have h1 : P10193689392560884230.a 1 = 4 := by
        have hs := hstep 0
        simp only [Nat.zero_add] at hs
        rw [h0] at hs
        have hf1 : P10193689392560884230.f1 1 = 2 := by
          simp only [P10193689392560884230.f1, SequenceMachineLib.memo_apply]
          norm_num
        rw [hf1] at hs
        rw [hs]
        norm_num
      constructor
      · simpa using h0
      · simpa using h1
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have heven : P10193689392560884230.a (2 * (m + 1)) =
          5 * ((m + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        rw [e, hstep (2 * m + 1), ih1, hf_even m]
        push_cast
        ring
      have hodd : P10193689392560884230.a (2 * (m + 1) + 1) =
          5 * ((m + 1 : ℕ) : ℤ) + 4 := by
        rw [hstep (2 * (m + 1)), heven, hf_odd m]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul m, (key m).1]
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · rw [(key m).2]
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

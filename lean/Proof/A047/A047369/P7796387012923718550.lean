import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3^(((n+1)^(n%5))%(n+1))]` -/
theorem A047369.P7796387012923718550.correct : A047369.P7796387012923718550.Spec := by
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 5⌋ = ((m / 5 : ℕ) : ℤ) := by
    intro m
    have hm : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
    have hr : m % 5 < 5 := Nat.mod_lt m (by norm_num)
    have hmQ : (m : ℚ) = 5 * ((m / 5 : ℕ) : ℚ) + ((m % 5 : ℕ) : ℚ) := by
      exact_mod_cast hm
    have hr0 : (0 : ℚ) ≤ ((m % 5 : ℕ) : ℚ) := by positivity
    have hr1 : ((m % 5 : ℕ) : ℚ) < 5 := by exact_mod_cast hr
    rw [Int.floor_eq_iff]
    have hcast : (((m / 5 : ℕ) : ℤ) : ℚ) = ((m / 5 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [hcast]
    constructor <;> linarith
  have hf1 : ∀ j, P7796387012923718550.f1 j = if j % 5 = 0 ∧ j ≠ 0 then 3 else 1 := by
    intro j
    simp only [P7796387012923718550.f1, SequenceMachineLib.memo_apply]
    by_cases hj5 : j % 5 = 0
    · by_cases hj0 : j = 0
      · subst hj0
        simp
      · have hmod : (j + 1) ^ (j % 5) % (j + 1) = 1 := by
          rw [hj5, pow_zero]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        simp [hj5, hj0]
    · obtain ⟨k, hk⟩ : ∃ k, j % 5 = k + 1 := ⟨j % 5 - 1, by omega⟩
      have hmod : (j + 1) ^ (j % 5) % (j + 1) = 0 := by
        rw [hk, pow_succ, mul_comm ((j + 1) ^ k) (j + 1)]
        exact Nat.mul_mod_right _ _
      rw [hmod]
      simp [hj5]
  have hmain : ∀ m : ℕ, (P7796387012923718550.a m : ℤ) = (m : ℤ) + 1 + 2 * (((m / 5 : ℕ) : ℤ)) := by
    intro m
    induction m with
    | zero =>
        have h0 : P7796387012923718550.a 0 = 1 := by
          simp only [P7796387012923718550.a, SequenceMachineLib.memo_apply]
          rw [Finset.sum_range_succ]
          simp [hf1 0]
        rw [h0]
        norm_num
    | succ n ih =>
        have hsum : P7796387012923718550.a (n + 1) = P7796387012923718550.a n + P7796387012923718550.f1 (n + 1) := by
          simp only [P7796387012923718550.a, SequenceMachineLib.memo_apply]
          rw [Finset.sum_range_succ]
        have hcast : (P7796387012923718550.a (n + 1) : ℤ) = (P7796387012923718550.a n : ℤ) + (P7796387012923718550.f1 (n + 1) : ℤ) := by
          exact_mod_cast hsum
        rw [hcast, ih]
        by_cases hdiv : (n + 1) % 5 = 0
        · have hd : (n + 1) / 5 = n / 5 + 1 := by omega
          have hf : P7796387012923718550.f1 (n + 1) = 3 := by
            rw [hf1 (n + 1)]
            simp [hdiv]
          rw [hf, hd]
          push_cast
          ring
        · have hd : (n + 1) / 5 = n / 5 := by omega
          have hf : P7796387012923718550.f1 (n + 1) = 1 := by
            rw [hf1 (n + 1)]
            simp [hdiv]
          rw [hf, hd]
          push_cast
          ring
  rw [hmain n]
  simp only [A047369, P276909241574497612.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor n]

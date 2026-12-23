import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A187318(n)-A288156(n)` -/
theorem A047295.P1338153131249035260.correct : A047295.P1338153131249035260.Spec := by
  intro n
  have hf : ∀ a : ℕ, ⌊(a : ℚ) / ((5 : ℕ) : ℚ)⌋ = ((a / 5 : ℕ) : ℤ) := by
    intro a
    rw [Int.floor_eq_iff]
    have h1 : a / 5 * 5 ≤ a := by omega
    have h2 : a < (a / 5 + 1) * 5 := by omega
    have h1q : (((a / 5 : ℕ) : ℤ) : ℚ) * 5 ≤ (a : ℚ) := by exact_mod_cast h1
    have h2q : (a : ℚ) < ((((a / 5 : ℕ) : ℤ) : ℚ) + 1) * 5 := by exact_mod_cast h2
    constructor <;> linarith
  have hf' : ∀ a : ℕ, ⌊(a : ℚ) / 5⌋ = ((a / 5 : ℕ) : ℤ) := by
    intro a
    simpa using hf a
  have h187 : ∀ n : ℕ, A187318 n = ⌊(9 * n : ℚ) / 5⌋ := fun n => rfl
  have h288 : ∀ n : ℕ, A288156 n = ⌊(2 * n + 1 : ℚ) / 5⌋ := fun n => rfl
  have hb : ∀ m : ℕ, A187318 m - A288156 m =
      (((9 * m) / 5 : ℕ) : ℤ) - (((2 * m + 1) / 5 : ℕ) : ℤ) := by
    intro m
    rw [h187 m, h288 m]
    have e1 : (9 * (m : ℚ)) / 5 = (((9 * m : ℕ) : ℚ) / 5) := by push_cast; ring
    have e2 : (2 * (m : ℚ) + 1) / 5 = (((2 * m + 1 : ℕ) : ℚ) / 5) := by push_cast; ring
    rw [e1, e2, hf', hf']
  have gnum0 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 0 0 = 0 := rfl
  have gnum1 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 1 0 = 1 := rfl
  have gnum2 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 2 0 = 1 := rfl
  have gnum3 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 3 0 = 2 := rfl
  have gnum4 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 4 0 = 2 := rfl
  have gnum5 : ([0, 1, 1, 2, 2, 1] : List ℤ).getD 5 0 = 1 := rfl
  have gden1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have gden2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have gden3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have gden4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have gden5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have gden6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have h0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    exact gnum0
  have h1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, gnum1, gden1]
  have h2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, gnum2, gden1, gden2]
  have h3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, gnum3, gden1, gden2, gden3]
  have h4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, gnum4, gden1, gden2, gden3, gden4]
  have h5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, h0, h1, h2, h3, h4, gnum5, gden1, gden2, gden3, gden4, gden5]
  have key : ∀ m : ℕ, SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m =
      (((9 * m) / 5 : ℕ) : ℤ) - (((2 * m + 1) / 5 : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 6
    · interval_cases m <;> simp [h0, h1, h2, h3, h4, h5]
    · have hm6 : 6 ≤ m := by omega
      have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m (by simp; omega) (by simp; omega)
      have hlag2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] m =
          SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) +
          SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) -
          SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
        simp [Finset.sum_range_succ, gden1, gden2, gden3, gden4, gden5, gden6] at hlag
        linarith
      rw [hlag2, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
      obtain ⟨q, r, hr, hm⟩ : ∃ q r : ℕ, r < 5 ∧ m = 5 * q + r + 6 :=
        ⟨(m - 6) / 5, (m - 6) % 5, Nat.mod_lt _ (by norm_num), by omega⟩
      subst hm
      have s1 : 5 * q + r + 6 - 1 = 5 * q + r + 5 := by omega
      have s5 : 5 * q + r + 6 - 5 = 5 * q + r + 1 := by omega
      have s6 : 5 * q + r + 6 - 6 = 5 * q + r := by omega
      rw [s1, s5, s6]
      interval_cases r <;> omega
  have hL : P1338153131249035260.a n =
      (((9 * n) / 5 : ℕ) : ℤ) - (((2 * n + 1) / 5 : ℕ) : ℤ) := by
    simp only [P1338153131249035260.a, SequenceMachineLib.memo_apply]
    exact hb n
  have hR : A047295 (n + 1) =
      (((9 * n) / 5 : ℕ) : ℤ) - (((2 * n + 1) / 5 : ℕ) : ℤ) := by
    simp only [A047295, A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    exact key n
  rw [hL, hR]

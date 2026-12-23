import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*round(2*n/3)+n` -/
theorem A047342.P4924324586204938995.correct : A047342.P4924324586204938995.Spec := by
  have hf0 : ∀ k : ℕ, P4924324586204938995.a (3 * k) = 7 * (k : ℤ) := by
    intro k
    have hfloor : ⌊2 * (((3 * k : ℕ) : ℚ) / 3) + 1 / 2⌋ = 2 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hnonneg : (0 : ℚ) ≤ 2 * (((3 * k : ℕ) : ℚ) / 3) := by positivity
    simp only [P4924324586204938995.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway]
    rw [if_pos hnonneg, hfloor]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P4924324586204938995.a (3 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    have hfloor : ⌊2 * (((3 * k + 1 : ℕ) : ℚ) / 3) + 1 / 2⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hnonneg : (0 : ℚ) ≤ 2 * (((3 * k + 1 : ℕ) : ℚ) / 3) := by positivity
    simp only [P4924324586204938995.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway]
    rw [if_pos hnonneg, hfloor]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P4924324586204938995.a (3 * k + 2) = 7 * (k : ℤ) + 4 := by
    intro k
    have hfloor : ⌊2 * (((3 * k + 2 : ℕ) : ℚ) / 3) + 1 / 2⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hnonneg : (0 : ℚ) ≤ 2 * (((3 * k + 2 : ℕ) : ℚ) / 3) := by positivity
    simp only [P4924324586204938995.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway]
    rw [if_pos hnonneg, hfloor]
    push_cast
    ring
  have hb0 : A047342.P2366620083164869497.a 0 = 0 := by
    simp only [A047342.P2366620083164869497.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : A047342.P2366620083164869497.a 1 = 3 := by
    simp only [A047342.P2366620083164869497.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : A047342.P2366620083164869497.a 2 = 4 := by
    simp only [A047342.P2366620083164869497.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb3 : A047342.P2366620083164869497.a 3 = 7 := by
    simp only [A047342.P2366620083164869497.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  intro n
  refine Nat.strong_induction_on n fun n ih => ?_
  simp only [A047342, Nat.add_sub_cancel]
  have ihb : ∀ m, m < n → P4924324586204938995.a m = A047342.P2366620083164869497.a m := by
    intro m hm
    have h := ih m hm
    simpa only [A047342, Nat.add_sub_cancel] using h
  by_cases hn4 : n < 4
  · interval_cases n
    · have h := hf0 0
      simp at h
      rw [h, hb0]
    · have h := hf1 0
      simp at h
      rw [h, hb1]
    · have h := hf2 0
      simp at h
      rw [h, hb2]
    · have h := hf0 1
      simp at h
      rw [h, hb3]
  · have hlen : ([0, 3, 4, 7] : List ℤ).length ≤ n := by
      have h4 : ([0, 3, 4, 7] : List ℤ).length = 4 := rfl
      rw [h4]
      omega
    have hrec : A047342.P2366620083164869497.a n =
        A047342.P2366620083164869497.a (n - 1) +
        A047342.P2366620083164869497.a (n - 3) -
        A047342.P2366620083164869497.a (n - 4) := by
      simp only [A047342.P2366620083164869497.a]
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
    rw [hrec, ← ihb (n - 1) (by omega), ← ihb (n - 3) (by omega), ← ihb (n - 4) (by omega)]
    have hmod : ∃ k r, r < 3 ∧ n = 3 * k + r := by
      refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨k, r, hr, rfl⟩ := hmod
    interval_cases r
    · simp only [add_zero]
      have e1 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
      have e2 : 3 * k - 3 = 3 * (k - 1) := by omega
      have e3 : 3 * k - 4 = 3 * (k - 2) + 2 := by omega
      have hk1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
      have hk2 : (((k - 2 : ℕ) : ℤ)) = (k : ℤ) - 2 := by omega
      rw [e1, e2, e3, hf0 k, hf2 (k - 1), hf0 (k - 1), hf2 (k - 2), hk1, hk2]
      ring
    · have e1 : 3 * k + 1 - 1 = 3 * k := by omega
      have e2 : 3 * k + 1 - 3 = 3 * (k - 1) + 1 := by omega
      have e3 : 3 * k + 1 - 4 = 3 * (k - 1) := by omega
      have hk1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
      rw [e1, e2, e3, hf1 k, hf0 k, hf1 (k - 1), hf0 (k - 1), hk1]
      ring
    · have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
      have e2 : 3 * k + 2 - 3 = 3 * (k - 1) + 2 := by omega
      have e3 : 3 * k + 2 - 4 = 3 * (k - 1) + 1 := by omega
      have hk1 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
      rw [e1, e2, e3, hf2 k, hf1 k, hf2 (k - 1), hf1 (k - 1), hk1]
      ring

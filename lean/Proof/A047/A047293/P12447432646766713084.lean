import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lcm(2, 2*n)-floor(n/4)` -/
theorem A047293.P12447432646766713084.correct : A047293.P12447432646766713084.Spec := by
  intro n
  have hex : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r := by
    refine ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 4
    omega
  obtain ⟨q, r, hr, rfl⟩ := hex
  simp only [P12447432646766713084.a, A047293, P14738419033984554259.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hlcm : Nat.lcm 2 (2 * (4 * q + r)) = 2 * (4 * q + r) := by
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact ⟨4 * q + r, by ring⟩
      · exact dvd_rfl
    · exact Nat.dvd_lcm_right 2 (2 * (4 * q + r))
  rw [hlcm]
  interval_cases r
  · simp only [add_zero]
    have hf : ⌊(((4 * q : ℕ) : ℚ)) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hc : ⌈(7 * (((4 * q : ℕ) : ℚ)) + 2) / 2⌉ = ((14 * q + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hf, hc]
    have hg : ⌊((((14 * q + 1 : ℕ) : ℤ) : ℚ)) / 2⌋ = ((7 * q : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hg]
    push_cast
    ring
  · have hf : ⌊(((4 * q + 1 : ℕ) : ℚ)) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hc : ⌈(7 * (((4 * q + 1 : ℕ) : ℚ)) + 2) / 2⌉ = ((14 * q + 5 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hf, hc]
    have hg : ⌊((((14 * q + 5 : ℕ) : ℤ) : ℚ)) / 2⌋ = ((7 * q + 2 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hg]
    push_cast
    ring
  · have hf : ⌊(((4 * q + 2 : ℕ) : ℚ)) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hc : ⌈(7 * (((4 * q + 2 : ℕ) : ℚ)) + 2) / 2⌉ = ((14 * q + 8 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hf, hc]
    have hg : ⌊((((14 * q + 8 : ℕ) : ℤ) : ℚ)) / 2⌋ = ((7 * q + 4 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hg]
    push_cast
    ring
  · have hf : ⌊(((4 * q + 3 : ℕ) : ℚ)) / 4⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hc : ⌈(7 * (((4 * q + 3 : ℕ) : ℚ)) + 2) / 2⌉ = ((14 * q + 12 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hf, hc]
    have hg : ⌊((((14 * q + 12 : ℕ) : ℤ) : ℚ)) / 2⌋ = ((7 * q + 6 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hg]
    push_cast
    ring

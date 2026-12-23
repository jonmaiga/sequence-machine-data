import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-n²%3` -/
theorem A047242.P6212117696201533628.correct : A047242.P6212117696201533628.Spec := by
  intro n
  simp only [P6212117696201533628.a, A047242, A047242.P3888921886104642664.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have harg : (((2 * (n + 1) : ℤ) - 2 : ℚ) / 3) = (2 * (n : ℚ)) / 3 := by
    push_cast
    ring
  rw [harg]
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · simp only [add_zero]
    have hf1 : ⌊(((3 * k : ℕ) : ℚ) / 3)⌋ = ((k : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * ((3 * k : ℕ) : ℚ) / 3)⌋ = (((2 * k : ℕ)) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hm : (3 * k) ^ 2 % 3 = 0 := by
      have hmod : (3 * k) % 3 = 0 := by omega
      rw [Nat.pow_mod, hmod]
    rw [hf1, hf2, hm]
    push_cast
    ring
  · have hf1 : ⌊(((3 * k + 1 : ℕ) : ℚ) / 3)⌋ = ((k : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * ((3 * k + 1 : ℕ) : ℚ) / 3)⌋ = (((2 * k : ℕ)) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hm : (3 * k + 1) ^ 2 % 3 = 1 := by
      have hmod : (3 * k + 1) % 3 = 1 := by omega
      rw [Nat.pow_mod, hmod]
    rw [hf1, hf2, hm]
    push_cast
    ring
  · have hf1 : ⌊(((3 * k + 2 : ℕ) : ℚ) / 3)⌋ = ((k : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hf2 : ⌊(2 * ((3 * k + 2 : ℕ) : ℚ) / 3)⌋ = (((2 * k + 1 : ℕ)) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hm : (3 * k + 2) ^ 2 % 3 = 1 := by
      have hmod : (3 * k + 2) % 3 = 2 := by omega
      rw [Nat.pow_mod, hmod]
    rw [hf1, hf2, hm]
    push_cast
    ring

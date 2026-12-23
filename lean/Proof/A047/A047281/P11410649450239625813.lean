import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[A058212(n)+n²]` -/
theorem A047281.P11410649450239625813.correct : A047281.P11410649450239625813.Spec := by
  show ∀ n, P11410649450239625813.a n = A047281 (n + 1)
  intro n
  have h58 : ∀ m : ℕ, A058212 m = 1 + ⌊((m : ℚ) * ((m : ℚ) - 3)) / 6⌋ := by
    intro m
    simp only [A058212, A058212.P4769622711738520392.a, SequenceMachineLib.memo_apply]
    push_cast
    ring_nf
  obtain ⟨k, hk⟩ : ∃ k, n = 6 * k ∨ n = 6 * k + 1 ∨ n = 6 * k + 2 ∨
      n = 6 * k + 3 ∨ n = 6 * k + 4 ∨ n = 6 * k + 5 := by
    refine ⟨n / 6, ?_⟩
    have h1 : n % 6 + 6 * (n / 6) = n := Nat.mod_add_div n 6
    have h2 : n % 6 < 6 := Nat.mod_lt n (by norm_num)
    omega
  rcases hk with hk | hk | hk | hk | hk | hk
  · subst hk
    have hF0 : ⌊(((6 * k : ℕ) : ℚ) * (((6 * k : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 - 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 1 : ℕ) : ℚ) * (((6 * k + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 - (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring
  · subst hk
    have hF0 : ⌊(((6 * k + 1 : ℕ) : ℚ) * (((6 * k + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 - (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 1 + 1 : ℕ) : ℚ) * (((6 * k + 1 + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k + 1 : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring
  · subst hk
    have hF0 : ⌊(((6 * k + 2 : ℕ) : ℚ) * (((6 * k + 2 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 2 + 1 : ℕ) : ℚ) * (((6 * k + 2 + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k + 2 : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring
  · subst hk
    have hF0 : ⌊(((6 * k + 3 : ℕ) : ℚ) * (((6 * k + 3 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 3 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 3 + 1 : ℕ) : ℚ) * (((6 * k + 3 + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 5 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k + 3 : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring
  · subst hk
    have hF0 : ⌊(((6 * k + 4 : ℕ) : ℚ) * (((6 * k + 4 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 5 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 4 + 1 : ℕ) : ℚ) * (((6 * k + 4 + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 7 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k + 4 : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring
  · subst hk
    have hF0 : ⌊(((6 * k + 5 : ℕ) : ℚ) * (((6 * k + 5 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 7 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hF1 : ⌊(((6 * k + 5 + 1 : ℕ) : ℚ) * (((6 * k + 5 + 1 : ℕ) : ℚ) - 3)) / 6⌋ =
        6 * (k : ℤ) ^ 2 + 9 * (k : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hG : ⌊(((6 * k + 5 : ℕ) : ℚ)) / 3⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P11410649450239625813.a, P11410649450239625813.f1, A047281,
      A047281.P516580499956932432.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, h58]
    rw [hF0, hF1, hG]
    push_cast
    ring

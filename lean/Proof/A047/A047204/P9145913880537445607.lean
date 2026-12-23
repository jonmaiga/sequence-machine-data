import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(5*(n+1)/2)-(-1)^(n+1)` -/
theorem A047204.P9145913880537445607.correct : A047204.P9145913880537445607.Spec := by
  have hstep : ∀ n, P10850442423767892952.a (n + 1) = 5 * (n : ℤ) + 7 - P10850442423767892952.a n := by
    intro n
    have hle : ([3] : List ℤ).length ≤ n + 1 := by simp only [List.length_cons, List.length_nil]; omega
    have hrec := SequenceMachineLib.rec_of_le ([3] : List ℤ) (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) hle
    simp only [P10850442423767892952.a]
    rw [hrec]
    simp only [Nat.add_sub_cancel]
    have hn : n < n + 1 := by omega
    rw [if_pos hn]
    push_cast
    ring
  have hb : ∀ n, P10850442423767892952.a n = ⌊(5 * (n + 1) : ℚ) / 2⌋ - (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have hlt : (0 : ℕ) < ([3] : List ℤ).length := by simp only [List.length_cons, List.length_nil]; omega
      have hrec := SequenceMachineLib.rec_of_lt ([3] : List ℤ) (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) hlt
      simp only [P10850442423767892952.a]
      rw [hrec]
      norm_num
    | succ n ih =>
      rw [hstep n, ih]
      have hpar : (∃ k, n = k + k) ∨ (∃ k, n = k + k + 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inl ⟨k, hk⟩
        · exact Or.inr ⟨k, by omega⟩
      rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp only [Nat.cast_add, Nat.cast_one]
        have hf1 : ⌊5 * ((k : ℚ) + (k : ℚ) + 1) / 2⌋ = 5 * (k : ℤ) + 2 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hf2 : ⌊5 * ((k : ℚ) + (k : ℚ) + 1 + 1) / 2⌋ = 5 * (k : ℤ) + 5 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hp1 : (-1 : ℤ) ^ (k + k + 1) = -1 := by
          have e : k + k + 1 = 2 * k + 1 := by ring
          rw [e, pow_succ, pow_mul]
          simp
        have hp2 : (-1 : ℤ) ^ (k + k + 1 + 1) = 1 := by
          have e : k + k + 1 + 1 = 2 * (k + 1) := by ring
          rw [e, pow_mul]
          simp
        rw [hf1, hf2, hp1, hp2]
        push_cast
        ring
      · simp only [Nat.cast_add, Nat.cast_one]
        have hf1 : ⌊5 * ((k : ℚ) + (k : ℚ) + 1 + 1) / 2⌋ = 5 * (k : ℤ) + 5 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hf2 : ⌊5 * ((k : ℚ) + (k : ℚ) + 1 + 1 + 1) / 2⌋ = 5 * (k : ℤ) + 7 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hp1 : (-1 : ℤ) ^ (k + k + 1 + 1) = 1 := by
          have e : k + k + 1 + 1 = 2 * (k + 1) := by ring
          rw [e, pow_mul]
          simp
        have hp2 : (-1 : ℤ) ^ (k + k + 1 + 1 + 1) = -1 := by
          have e : k + k + 1 + 1 + 1 = 2 * (k + 1) + 1 := by ring
          rw [e, pow_succ, pow_mul]
          simp
        rw [hf1, hf2, hp1, hp2]
        push_cast
        ring
  intro n
  simp only [P9145913880537445607.a, SequenceMachineLib.memo_apply, A047204, Nat.add_sub_cancel]
  exact (hb n).symm

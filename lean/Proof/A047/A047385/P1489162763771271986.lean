import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*(n-a(n-1)/7)` with `a(0)=2` -/
theorem A047385.P1489162763771271986.correct : A047385.P1489162763771271986.Spec := by
  have hf : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = ((m / 2 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have h : 2 * (m / 2) ≤ m := by omega
      have h' : ((2 * (m / 2) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
    · have h : m < 2 * (m / 2) + 2 := by omega
      have h' : (m : ℚ) < ((2 * (m / 2) + 2 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
  have hA : ∀ n : ℕ, (A047385 (n + 1) : ℚ) =
      4 * ((n : ℚ) + 1) - 2 - (((n + 1) / 2 : ℕ) : ℚ) := by
    intro n
    have h1 : A047385 (n + 1) =
        (4 * (n + 1) : ℤ) - 2 - ⌊(((n + 1 : ℕ) : ℚ)) / 2⌋ := by
      simp [A047385, A047385.P5979542889575210673.a]
    rw [h1, hf (n + 1)]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Int.cast_ofNat]
  have ha0 : P1489162763771271986.a 0 = 2 := by
    have hlen0 : 0 < List.length ([2] : List ℚ) := by decide
    have h0 := SequenceMachineLib.rec_of_lt (α := ℚ) [2]
      (fun n a => 7 * ((n : ℚ) - a (n - 1) / 7)) (n := 0) hlen0
    unfold P1489162763771271986.a
    rw [h0]; rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [ha0, hA 0]; norm_num
    | succ k =>
      have hle_len : List.length ([2] : List ℚ) ≤ k + 1 := by
        show (1 : ℕ) ≤ k + 1
        omega
      have ha : P1489162763771271986.a (k + 1) =
          7 * (((k + 1 : ℕ) : ℚ) - P1489162763771271986.a k / 7) := by
        have hle := SequenceMachineLib.rec_of_le (α := ℚ) [2]
          (fun n a => 7 * ((n : ℚ) - a (n - 1) / 7)) (n := k + 1) hle_len
        have hk : k < k + 1 := by omega
        unfold P1489162763771271986.a
        rw [hle]
        simp only [Nat.add_sub_cancel]
        rw [if_pos hk]
      have hdiv : (k + 1) / 2 + ((k + 1) + 1) / 2 = k + 1 := by omega
      have hdiv' : (((k + 1) / 2 : ℕ) : ℚ) + ((((k + 1) + 1) / 2 : ℕ) : ℚ) =
          (k : ℚ) + 1 := by
        have hcast : (((k + 1) / 2 + ((k + 1) + 1) / 2 : ℕ) : ℚ) =
            ((k + 1 : ℕ) : ℚ) := by exact_mod_cast hdiv
        push_cast at hcast
        exact hcast
      rw [ha, ih k (by omega), hA k, hA (k + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [hdiv']

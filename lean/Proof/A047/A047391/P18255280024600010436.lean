import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=8` -/
theorem A047391.P18255280024600010436.correct : A047391.P18255280024600010436.Spec := by
  intro n
  have hf : ∀ m : ℕ, A047391 (m + 1) = (m : ℤ) + ⌊((4 * (m : ℚ) + 3) / 3)⌋ := by
    intro m
    unfold A047391 A047391.P4342711291905320168.a
    simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have key : ∀ n : ℕ, P18255280024600010436.a n = (n : ℤ) + ⌊((4 * (n : ℚ) + 3) / 3)⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · unfold P18255280024600010436.a
        rw [SequenceMachineLib.rec_of_lt (n := n) [1, 3, 5, 8] _ (by simpa using hn)]
        interval_cases n <;> simp <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        have hrec : P18255280024600010436.a n = P18255280024600010436.a (n - 1) + P18255280024600010436.a (n - 3) - P18255280024600010436.a (n - 4) := by
          unfold P18255280024600010436.a
          rw [SequenceMachineLib.rec_of_le (n := n) [1, 3, 5, 8] _ (by simpa using hn4)]
          simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have e1z : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ n)]
          simp
        have e3z : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by
          rw [Nat.cast_sub (by omega : (3 : ℕ) ≤ n)]
          simp
        have e4z : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by
          rw [Nat.cast_sub (by omega : (4 : ℕ) ≤ n)]
          simp
        have e1q : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ n)]
          simp
        have e3q : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
          rw [Nat.cast_sub (by omega : (3 : ℕ) ≤ n)]
          simp
        have e4q : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
          rw [Nat.cast_sub (by omega : (4 : ℕ) ≤ n)]
          simp
        rw [e1z, e3z, e4z, e1q, e3q, e4q]
        have hfN : ⌊((4 * (n : ℚ) + 3) / 3)⌋ = ⌊((4 * ((n : ℚ) - 3) + 3) / 3)⌋ + 4 := by
          have harg : (4 * (n : ℚ) + 3) / 3 = (4 * ((n : ℚ) - 3) + 3) / 3 + ((4 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [harg, Int.floor_add_intCast]
        have hf1 : ⌊((4 * ((n : ℚ) - 1) + 3) / 3)⌋ = ⌊((4 * ((n : ℚ) - 4) + 3) / 3)⌋ + 4 := by
          have harg : (4 * ((n : ℚ) - 1) + 3) / 3 = (4 * ((n : ℚ) - 4) + 3) / 3 + ((4 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [harg, Int.floor_add_intCast]
        rw [hfN, hf1]
        ring
  rw [key n, hf n]

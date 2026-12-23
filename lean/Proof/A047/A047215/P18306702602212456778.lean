import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5-ceil(-a(n-2))` with `a(0)=0, a(1)=2` -/
theorem A047215.P18306702602212456778.correct : A047215.P18306702602212456778.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [A047215, P18306702602212456778.a, P13086733239284223739.a, SequenceMachineLib.rec_of_lt] <;> norm_num
    · have h2le : 2 ≤ n := by omega
      have hlt : n - 2 < n := by omega
      have ih1 := ih (n - 2) hlt
      have hx := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2] (fun n a => 5 - (-a (n - 2))) (n := n) h2le
      simp only [P18306702602212456778.a, P13086733239284223739.a, A047215, SequenceMachineLib.memo_apply] at ih1 ⊢
      rw [hx]
      simp only [if_pos hlt]
      rw [ih1]
      have hcast : (((n - 2 : ℕ) : ℚ)) = (n : ℚ) - 2 := by
        rw [Nat.cast_sub h2le]
        simp
      have hEq : (5 * (n : ℚ)) / 2 = (5 * ((n - 2 : ℕ) : ℚ)) / 2 + ((5 : ℤ) : ℚ) := by
        rw [hcast]
        push_cast
        ring
      rw [hEq, Int.floor_add_intCast]
      ring

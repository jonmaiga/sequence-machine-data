import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7-ceil(-a(n-2))` with `a(0)=1, a(1)=5` -/
theorem A047383.P11577957202919532585.correct : A047383.P11577957202919532585.Spec := by
  have ha0 : P11577957202919532585.a 0 = 1 := by
    simp [P11577957202919532585.a, SequenceMachineLib.rec_of_lt]
  have ha1 : P11577957202919532585.a 1 = 5 := by
    simp [P11577957202919532585.a, SequenceMachineLib.rec_of_lt]
  have hb0 : P13166064916328592741.a 0 = 1 := by
    simp only [P13166064916328592741.a, SequenceMachineLib.memo_apply]
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have hb1 : P13166064916328592741.a 1 = 5 := by
    simp only [P13166064916328592741.a, SequenceMachineLib.memo_apply]
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have harec : ∀ n : ℕ, 2 ≤ n →
      P11577957202919532585.a n = 7 - (-P11577957202919532585.a (n - 2)) := by
    intro n hn
    have hlen : ([1, 5] : List ℤ).length ≤ n := by simpa using hn
    have hlt : n - 2 < n := by omega
    have h := SequenceMachineLib.rec_of_le (n := n) [1, 5] (fun n a => 7 - (-a (n - 2))) hlen
    simpa [P11577957202919532585.a, hlt] using h
  have key : ∀ n : ℕ, P11577957202919532585.a n = P13166064916328592741.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · interval_cases n <;> simp [ha0, ha1, hb0, hb1]
      · have hn2 : 2 ≤ n := by omega
        have hstep : P13166064916328592741.a n = P13166064916328592741.a (n - 2) + 7 := by
          simp only [P13166064916328592741.a, SequenceMachineLib.memo_apply]
          have hcast : (((n - 2 : ℕ) : ℚ)) = (n : ℚ) - 2 := by
            rw [Nat.cast_sub hn2]
            simp
          have hq : (7 * (n : ℚ) + 2) / 2 = (7 * (((n - 2 : ℕ) : ℚ)) + 2) / 2 + 7 := by
            rw [hcast]
            ring
          rw [hq, Int.ceil_eq_iff]
          have hx := Int.ceil_eq_iff.mp (Eq.refl ⌈(7 * (((n - 2 : ℕ) : ℚ)) + 2) / 2⌉)
          obtain ⟨hx1, hx2⟩ := hx
          push_cast
          constructor <;> linarith
        rw [harec n hn2, ih (n - 2) (by omega), hstep]
        ring
  intro n
  rw [key n]
  simp [A047383]

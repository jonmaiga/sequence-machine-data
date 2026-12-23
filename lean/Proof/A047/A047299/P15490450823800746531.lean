import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(7*and(n, n)/5)` -/
theorem A047299.P15490450823800746531.correct : A047299.P15490450823800746531.Spec := by
  intro n
  have hland : Nat.land n n = n := by simp
  have hn : n + 1 - 1 = n := by omega
  have key : ∀ m : ℕ, ⌊7 * (m : ℚ) / 5 + 1 / 2⌋ = ⌊(7 * (m : ℚ) + 2) / 5⌋ := by
    intro m
    have h1 := Int.floor_le ((7 * (m : ℚ) + 2) / 5)
    have h2 := Int.lt_floor_add_one ((7 * (m : ℚ) + 2) / 5)
    have hint : 7 * (m : ℤ) + 2 ≤ 5 * ⌊(7 * (m : ℚ) + 2) / 5⌋ + 4 := by
      have h2' : 7 * ((m : ℤ) : ℚ) + 2 < 5 * (⌊(7 * (m : ℚ) + 2) / 5⌋ : ℚ) + 5 := by
        push_cast
        linarith
      have hint' : 7 * (m : ℤ) + 2 < 5 * ⌊(7 * (m : ℚ) + 2) / 5⌋ + 5 := by
        exact_mod_cast h2'
      omega
    have hintq : 7 * (m : ℚ) + 2 ≤ 5 * (⌊(7 * (m : ℚ) + 2) / 5⌋ : ℚ) + 4 := by
      exact_mod_cast hint
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  simp only [P15490450823800746531.a, A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, hland, hn]
  unfold SequenceMachineLib.roundAway
  rw [if_pos (by positivity)]
  convert key n using 2 <;> push_cast <;> ring

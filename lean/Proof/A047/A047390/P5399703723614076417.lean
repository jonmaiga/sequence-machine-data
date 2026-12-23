import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(1, 2*n)+(n-1)/3)` -/
theorem A047390.P5399703723614076417.correct : A047390.P5399703723614076417.Spec := by
  intro n
  have hlor : Nat.lor 1 (2 * n) = 2 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor] <;> omega
    | succ i =>
      have e1 : (2 * n) / 2 = n := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      have h1 : Nat.testBit 1 (i + 1) = false := by
        rw [← Nat.testBit_div_two]
        simp
      have ha : Nat.testBit (2 * n) (i + 1) = Nat.testBit n i := by
        rw [← Nat.testBit_div_two, e1]
      have hb : Nat.testBit (2 * n + 1) (i + 1) = Nat.testBit n i := by
        rw [← Nat.testBit_div_two, e2]
      simp [Nat.testBit_lor, h1, ha, hb]
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  · simp only [P5399703723614076417.a, A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor]
    have hceil : ⌈(((3 * k : ℕ) : ℚ)) / 3⌉ = (k : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> ring_nf <;> linarith
  · simp only [P5399703723614076417.a, A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor]
    have hceil : ⌈(((3 * k + 1 : ℕ) : ℚ)) / 3⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> ring_nf <;> linarith
  · simp only [P5399703723614076417.a, A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor]
    have hceil : ⌈(((3 * k + 2 : ℕ) : ℚ)) / 3⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, Int.floor_eq_iff]
    constructor <;> push_cast <;> ring_nf <;> linarith

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(∑{#}[3, n/#!])` -/
theorem A047399.P13410084823914036763.correct : A047399.P13410084823914036763.Spec := by
  intro n
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range (3 + 1), (m : ℚ) / (Nat.factorial k : ℚ)) =
      8 * (m : ℚ) / 3 := by
    intro m
    have hf0 : Nat.factorial 0 = 1 := rfl
    have hf1 : Nat.factorial 1 = 1 := rfl
    have hf2 : Nat.factorial 2 = 2 := rfl
    have hf3 : Nat.factorial 3 = 6 := rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty, hf0, hf1, hf2, hf3]
    push_cast
    ring
  have ha : ∀ m : ℕ, P13410084823914036763.a m = ⌈8 * (m : ℚ) / 3⌉ := by
    intro m
    simp only [P13410084823914036763.a, P13410084823914036763.f1, SequenceMachineLib.memo_apply]
    rw [hsum m]
  have hceil0 : ∀ k : ℕ, ⌈8 * ((3 * k : ℕ) : ℚ) / 3⌉ = 8 * (k : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil1 : ∀ k : ℕ, ⌈8 * ((3 * k + 1 : ℕ) : ℚ) / 3⌉ = 8 * (k : ℤ) + 3 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil2 : ∀ k : ℕ, ⌈8 * ((3 * k + 2 : ℕ) : ℚ) / 3⌉ = 8 * (k : ℤ) + 6 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor0 : ∀ k : ℕ, ⌊((3 * k : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor1 : ∀ k : ℕ, ⌊((3 * k + 1 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor2 : ∀ k : ℕ, ⌊((3 * k + 2 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hcase0 : ∀ k : ℕ, P13410084823914036763.a (3 * k) = A047399 (3 * k + 1) := by
    intro k
    have hleft : P13410084823914036763.a (3 * k) = 8 * (k : ℤ) := by
      rw [ha]
      exact hceil0 k
    have hright : A047399 (3 * k + 1) = 8 * (k : ℤ) := by
      simp only [A047399, A047399.P14141221754204852956.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor0 k]
      push_cast
      ring
    rw [hleft, hright]
  have hcase1 : ∀ k : ℕ, P13410084823914036763.a (3 * k + 1) =
      A047399 (3 * k + 1 + 1) := by
    intro k
    have hleft : P13410084823914036763.a (3 * k + 1) = 8 * (k : ℤ) + 3 := by
      rw [ha]
      exact hceil1 k
    have hright : A047399 (3 * k + 1 + 1) = 8 * (k : ℤ) + 3 := by
      simp only [A047399, A047399.P14141221754204852956.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor1 k]
      push_cast
      ring
    rw [hleft, hright]
  have hcase2 : ∀ k : ℕ, P13410084823914036763.a (3 * k + 2) =
      A047399 (3 * k + 2 + 1) := by
    intro k
    have hleft : P13410084823914036763.a (3 * k + 2) = 8 * (k : ℤ) + 6 := by
      rw [ha]
      exact hceil2 k
    have hright : A047399 (3 * k + 2 + 1) = 8 * (k : ℤ) + 6 := by
      simp only [A047399, A047399.P14141221754204852956.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor2 k]
      push_cast
      ring
    rw [hleft, hright]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hn : n = 3 * (n / 3) := by omega
    rw [hn]
    exact hcase0 (n / 3)
  · have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn]
    exact hcase1 (n / 3)
  · have hn : n = 3 * (n / 3) + 2 := by omega
    rw [hn]
    exact hcase2 (n / 3)

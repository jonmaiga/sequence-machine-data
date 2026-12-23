import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, n)+3]-3` -/
theorem A047345.P15314045794441652346.correct : A047345.P15314045794441652346.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047345 (m + 1) = ⌈(7 * (m : ℚ)) / 2⌉ := by
    intro m
    simp [A047345, A047345.P6949138983340683766.a]
  have hland : ∀ j : ℕ, Nat.land 1 j = j % 2 := by
    intro j
    first
      | omega
      | simp [Nat.land_comm]
      | simp [Nat.land_comm, Nat.and_one]
  have h1 : ∀ j : ℕ, (P15314045794441652346.f1 j : ℤ) = 3 + (((j % 2 : ℕ)) : ℤ) := by
    intro j
    simp only [P15314045794441652346.f1, SequenceMachineLib.memo_apply, hland]
    push_cast
    ring
  have ha : ∀ k : ℕ, P15314045794441652346.a (k + 1)
      = P15314045794441652346.a k + 3 + ((((k + 1) % 2 : ℕ)) : ℤ) := by
    intro k
    simp only [P15314045794441652346.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Nat.cast_add]
    rw [h1 (k + 1)]
    ring
  rw [hA n]
  induction n with
  | zero =>
    simp [P15314045794441652346.a, P15314045794441652346.f1, hland]
  | succ k ih =>
    rw [ha k, ih]
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hmod : (t + t + 1) % 2 = 1 := by omega
      have hc0 : ⌈(7 * (((t + t : ℕ)) : ℚ)) / 2⌉ = 7 * (t : ℤ) := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc1 : ⌈(7 * (((t + t + 1 : ℕ)) : ℚ)) / 2⌉ = 7 * (t : ℤ) + 4 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hc0, hc1, hmod]
      push_cast
      ring
    · have hmod : (2 * t + 1 + 1) % 2 = 0 := by omega
      have hc0 : ⌈(7 * (((2 * t + 1 : ℕ)) : ℚ)) / 2⌉ = 7 * (t : ℤ) + 4 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      have hc1 : ⌈(7 * (((2 * t + 1 + 1 : ℕ)) : ℚ)) / 2⌉ = 7 * (t : ℤ) + 7 := by
        rw [Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hc0, hc1, hmod]
      push_cast
      ring

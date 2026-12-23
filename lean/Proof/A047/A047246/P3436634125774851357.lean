import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(6/5*floor(5*n/4))` -/
theorem A047246.P3436634125774851357.correct : A047246.P3436634125774851357.Spec := by
  intro n
  have floor_shift : ∀ (x : ℚ) (k : ℤ), ⌊x + (k : ℚ)⌋ = ⌊x⌋ + k := by
    intro x k
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have hx := Int.floor_le x
      linarith
    · have hx := Int.lt_floor_add_one x
      linarith
  have hshift : ∀ m : ℕ, P3436634125774851357.a (m + 4) = P3436634125774851357.a m + 6 := by
    intro m
    simp only [P3436634125774851357.a, SequenceMachineLib.memo_apply]
    have h1 : ⌊(5 * ((m + 4 : ℕ) : ℚ)) / 4⌋ = ⌊(5 * (m : ℚ)) / 4⌋ + 5 := by
      have heq : (5 * ((m + 4 : ℕ) : ℚ)) / 4 = (5 * (m : ℚ)) / 4 + ((5 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [heq, floor_shift]
    rw [h1]
    have heq2 : (6 : ℚ) / 5 * (((⌊(5 * (m : ℚ)) / 4⌋ + 5 : ℤ)) : ℚ) =
        (6 : ℚ) / 5 * (⌊(5 * (m : ℚ)) / 4⌋ : ℚ) + ((6 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq2, floor_shift]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [P3436634125774851357.a, A047246, A047246.P8842605921146798613.a,
          SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
    · have h4 : 4 ≤ n := Nat.le_of_not_lt hn
      have hlen : ([0, 1, 2, 3] : List ℕ).length ≤ n := by simpa using h4
      have hrec : A047246.P8842605921146798613.a n =
          A047246.P8842605921146798613.a (n - 4) + 6 := by
        have hlt : n - 4 < n := by omega
        unfold A047246.P8842605921146798613.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp only []
        rw [if_pos hlt]
      have hPn : P3436634125774851357.a n = P3436634125774851357.a (n - 4) + 6 := by
        have hh := hshift (n - 4)
        rwa [Nat.sub_add_cancel h4] at hh
      have hih := ih (n - 4) (by omega)
      simp only [A047246, Nat.add_sub_cancel] at hih ⊢
      rw [hPn, hih, hrec]
      push_cast
      ring

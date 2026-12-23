import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(n/4)+ceil(3*n/2)` -/
theorem A047297.P5223854200255735155.correct : A047297.P5223854200255735155.Spec := by
  intro n
  have hadd : ∀ (x : ℚ) (k : ℤ), ⌈x + (k : ℚ)⌉ = ⌈x⌉ + k := by
    intro x k
    have h : (⌈x⌉ : ℚ) - 1 < x ∧ x ≤ (⌈x⌉ : ℚ) := Int.ceil_eq_iff.mp rfl
    rw [Int.ceil_eq_iff]
    constructor
    · push_cast
      linarith [h.1]
    · push_cast
      linarith [h.2]
  have hr0 : P6545727981941344053.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [P6545727981941344053.a] using h
  have hr1 : P6545727981941344053.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [P6545727981941344053.a] using h
  have hr2 : P6545727981941344053.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [P6545727981941344053.a] using h
  have hr3 : P6545727981941344053.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [P6545727981941344053.a] using h
  have hr4 : P6545727981941344053.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [P6545727981941344053.a] using h
  have hb0 : P5223854200255735155.a 0 = 0 := by
    have c1 : ⌈((0 : ℕ) : ℚ) / 4⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    have c2 : ⌈(3 * ((0 : ℕ) : ℚ)) / 2⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    show ⌈((0 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((0 : ℕ) : ℚ)) / 2⌉ = 0
    rw [c1, c2]
    norm_num
  have hb1 : P5223854200255735155.a 1 = 3 := by
    have c1 : ⌈((1 : ℕ) : ℚ) / 4⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    have c2 : ⌈(3 * ((1 : ℕ) : ℚ)) / 2⌉ = 2 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    show ⌈((1 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((1 : ℕ) : ℚ)) / 2⌉ = 3
    rw [c1, c2]
    norm_num
  have hb2 : P5223854200255735155.a 2 = 4 := by
    have c1 : ⌈((2 : ℕ) : ℚ) / 4⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    have c2 : ⌈(3 * ((2 : ℕ) : ℚ)) / 2⌉ = 3 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    show ⌈((2 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((2 : ℕ) : ℚ)) / 2⌉ = 4
    rw [c1, c2]
    norm_num
  have hb3 : P5223854200255735155.a 3 = 6 := by
    have c1 : ⌈((3 : ℕ) : ℚ) / 4⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    have c2 : ⌈(3 * ((3 : ℕ) : ℚ)) / 2⌉ = 5 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    show ⌈((3 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((3 : ℕ) : ℚ)) / 2⌉ = 6
    rw [c1, c2]
    norm_num
  have hb4 : P5223854200255735155.a 4 = 7 := by
    have c1 : ⌈((4 : ℕ) : ℚ) / 4⌉ = 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    have c2 : ⌈(3 * ((4 : ℕ) : ℚ)) / 2⌉ = 6 := by
      rw [Int.ceil_eq_iff]
      constructor <;> norm_num
    show ⌈((4 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((4 : ℕ) : ℚ)) / 2⌉ = 7
    rw [c1, c2]
    norm_num
  have hshift : ∀ k : ℕ, P5223854200255735155.a (k + 4) = P5223854200255735155.a k + 7 := by
    intro k
    have e1 : ((k + 4 : ℕ) : ℚ) / 4 = ((k : ℚ) / 4) + ((1 : ℤ) : ℚ) := by
      push_cast
      ring
    have e2 : (3 * ((k + 4 : ℕ) : ℚ)) / 2 = (3 * (k : ℚ)) / 2 + ((6 : ℤ) : ℚ) := by
      push_cast
      ring
    show ⌈((k + 4 : ℕ) : ℚ) / 4⌉ + ⌈(3 * ((k + 4 : ℕ) : ℚ)) / 2⌉ = (⌈(k : ℚ) / 4⌉ + ⌈(3 * (k : ℚ)) / 2⌉) + 7
    rw [e1, e2, hadd ((k : ℚ) / 4) 1, hadd ((3 * (k : ℚ)) / 2) 6]
    ring
  have key : ∀ n : ℕ, P5223854200255735155.a n = P6545727981941344053.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n
        · rw [hb0, hr0]
        · rw [hb1, hr1]
        · rw [hb2, hr2]
        · rw [hb3, hr3]
        · rw [hb4, hr4]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 5 := ⟨n - 5, by omega⟩
        have hR : P6545727981941344053.a (m + 5) = P6545727981941344053.a (m + 4) + P6545727981941344053.a (m + 1) - P6545727981941344053.a m := by
          have h := SequenceMachineLib.rec_of_le [(0 : ℤ), 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := m + 5) (Nat.le_add_left 5 m)
          simpa [P6545727981941344053.a, show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega] using h
        rw [hR, ← ih (m + 4) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega)]
        have s1 := hshift m
        have s2 := hshift (m + 1)
        have e : m + 5 = (m + 1) + 4 := by omega
        rw [e, s2, s1]
        ring
  exact key n

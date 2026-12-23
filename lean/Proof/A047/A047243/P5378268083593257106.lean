import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*or(1, n)+n` -/
theorem A047243.P5378268083593257106.correct : A047243.P5378268083593257106.Spec := by
  intro n
  have ha_def : ∀ k : ℕ, P5378268083593257106.a k = 2 * Nat.lor 1 k + k := by
    intro k
    simp only [P5378268083593257106.a, SequenceMachineLib.memo_apply]
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have ha_even : ∀ k : ℕ, P5378268083593257106.a (2 * k) = 6 * k + 2 := by
    intro k
    rw [ha_def, hlor_even]
    ring
  have ha_odd : ∀ k : ℕ, P5378268083593257106.a (2 * k + 1) = 6 * k + 3 := by
    intro k
    rw [ha_def, hlor_odd]
    ring
  have hb0 : P5660519100337839406.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (n := 0) [2, 3]
      (fun n a => a (n - 2) + 6) (by decide)
    simpa [P5660519100337839406.a] using h
  have hb1 : P5660519100337839406.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (n := 1) [2, 3]
      (fun n a => a (n - 2) + 6) (by decide)
    simpa [P5660519100337839406.a] using h
  have hb_step : ∀ m : ℕ, P5660519100337839406.a (m + 2) =
      P5660519100337839406.a m + 6 := by
    intro m
    have hlen : ([2, 3] : List ℕ).length ≤ m + 2 := by
      simp only [List.length_cons, List.length_nil]
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (n := m + 2) [2, 3]
      (fun n a => a (n - 2) + 6) hlen
    simpa [P5660519100337839406.a, show m + 2 - 2 = m by omega,
      show m < m + 2 by omega] using h
  have ha_step : ∀ m : ℕ, P5378268083593257106.a (m + 2) =
      P5378268083593257106.a m + 6 := by
    intro m
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨k, hk⟩ := hm
      have hm2 : m = 2 * k := by omega
      have hm3 : m + 2 = 2 * (k + 1) := by omega
      rw [hm3, hm2, ha_even, ha_even]
      ring
    · obtain ⟨k, hk⟩ := hm
      have hm2 : m = 2 * k + 1 := by omega
      have hm3 : m + 2 = 2 * (k + 1) + 1 := by omega
      rw [hm3, hm2, ha_odd, ha_odd]
      ring
  have hpair : ∀ m : ℕ, P5378268083593257106.a m = P5660519100337839406.a m ∧
      P5378268083593257106.a (m + 1) = P5660519100337839406.a (m + 1) := by
    intro m
    induction m with
    | zero =>
        constructor
        · have ha0 : P5378268083593257106.a 0 = 2 := by
            simpa using ha_even 0
          rw [ha0, hb0]
        · have ha1 : P5378268083593257106.a 1 = 3 := by
            simpa using ha_odd 0
          show P5378268083593257106.a 1 = P5660519100337839406.a 1
          rw [ha1, hb1]
    | succ m ih =>
        obtain ⟨ih1, ih2⟩ := ih
        constructor
        · exact ih2
        · show P5378268083593257106.a (m + 1 + 1) =
            P5660519100337839406.a (m + 1 + 1)
          rw [show m + 1 + 1 = m + 2 by omega, ha_step m, hb_step m, ih1]
  have hmain : P5378268083593257106.a n = P5660519100337839406.a n :=
    (hpair n).1
  have hrhs : A047243 (n + 1) = (P5660519100337839406.a n : ℤ) := by
    simp [A047243]
  rw [hrhs, hmain]

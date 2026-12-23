import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, 7*n+3)/4)` -/
theorem A047298.P8976901264953447552.correct : A047298.P8976901264953447552.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor_even : ∀ m : ℕ, Nat.lor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
    | succ j =>
      have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ j := by positivity
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have hd1 : (2 * m) / 2 = m := by omega
      have hd2 : (2 * m + 1) / 2 = m := by omega
      simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
  have hlor_odd : ∀ m : ℕ, Nat.lor 1 (2 * m + 1) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
    | succ j =>
      have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ j := by positivity
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      simp [Nat.testBit_lor, h1]
  obtain ⟨k, hk | hk | hk | hk⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
  · subst hk
    have hlor_n : Nat.lor 1 (7 * (4 * k) + 3) = 28 * k + 3 := by
      rw [show 7 * (4 * k) + 3 = 2 * (14 * k + 1) + 1 by ring, hlor_odd]
      ring
    have ha : P8976901264953447552.a (4 * k) = SequenceMachineLib.roundAway (((Nat.lor 1 (7 * (4 * k) + 3) : ℕ) : ℚ) / 4) := by
      first | rfl | simp [P8976901264953447552.a]
    have hA : A047298 (4 * k + 1) = ⌈((⌈(7 * ((4 * k : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ := by
      first | rfl | simp [A047298, A047298.P550719812268701662.a]
    have hinner : ⌈(7 * ((4 * k : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have houter : ⌈(((14 * (k : ℤ) + 1 : ℤ) : ℚ) / 2)⌉ = 7 * (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloor : ⌊(((28 * k + 3 : ℕ) : ℚ) / 4 + 1 / 2)⌋ = 7 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hpos : (0 : ℚ) ≤ (((28 * k + 3 : ℕ) : ℚ) / 4) := by positivity
    rw [ha, hA, hlor_n]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hpos, hfloor, hinner, houter]
  · subst hk
    have hlor_n : Nat.lor 1 (7 * (4 * k + 1) + 3) = 28 * k + 11 := by
      rw [show 7 * (4 * k + 1) + 3 = 2 * (14 * k + 5) by ring, hlor_even]
      ring
    have ha : P8976901264953447552.a (4 * k + 1) = SequenceMachineLib.roundAway (((Nat.lor 1 (7 * (4 * k + 1) + 3) : ℕ) : ℚ) / 4) := by
      first | rfl | simp [P8976901264953447552.a]
    have hA : A047298 (4 * k + 1 + 1) = ⌈((⌈(7 * ((4 * k + 1 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ := by
      first | rfl | simp [A047298, A047298.P550719812268701662.a]
    have hinner : ⌈(7 * ((4 * k + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have houter : ⌈(((14 * (k : ℤ) + 5 : ℤ) : ℚ) / 2)⌉ = 7 * (k : ℤ) + 3 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloor : ⌊(((28 * k + 11 : ℕ) : ℚ) / 4 + 1 / 2)⌋ = 7 * (k : ℤ) + 3 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hpos : (0 : ℚ) ≤ (((28 * k + 11 : ℕ) : ℚ) / 4) := by positivity
    rw [ha, hA, hlor_n]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hpos, hfloor, hinner, houter]
  · subst hk
    have hlor_n : Nat.lor 1 (7 * (4 * k + 2) + 3) = 28 * k + 17 := by
      rw [show 7 * (4 * k + 2) + 3 = 2 * (14 * k + 8) + 1 by ring, hlor_odd]
      ring
    have ha : P8976901264953447552.a (4 * k + 2) = SequenceMachineLib.roundAway (((Nat.lor 1 (7 * (4 * k + 2) + 3) : ℕ) : ℚ) / 4) := by
      first | rfl | simp [P8976901264953447552.a]
    have hA : A047298 (4 * k + 2 + 1) = ⌈((⌈(7 * ((4 * k + 2 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ := by
      first | rfl | simp [A047298, A047298.P550719812268701662.a]
    have hinner : ⌈(7 * ((4 * k + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 8 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have houter : ⌈(((14 * (k : ℤ) + 8 : ℤ) : ℚ) / 2)⌉ = 7 * (k : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloor : ⌊(((28 * k + 17 : ℕ) : ℚ) / 4 + 1 / 2)⌋ = 7 * (k : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hpos : (0 : ℚ) ≤ (((28 * k + 17 : ℕ) : ℚ) / 4) := by positivity
    rw [ha, hA, hlor_n]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hpos, hfloor, hinner, houter]
  · subst hk
    have hlor_n : Nat.lor 1 (7 * (4 * k + 3) + 3) = 28 * k + 25 := by
      rw [show 7 * (4 * k + 3) + 3 = 2 * (14 * k + 12) by ring, hlor_even]
      ring
    have ha : P8976901264953447552.a (4 * k + 3) = SequenceMachineLib.roundAway (((Nat.lor 1 (7 * (4 * k + 3) + 3) : ℕ) : ℚ) / 4) := by
      first | rfl | simp [P8976901264953447552.a]
    have hA : A047298 (4 * k + 3 + 1) = ⌈((⌈(7 * ((4 * k + 3 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2)⌉ := by
      first | rfl | simp [A047298, A047298.P550719812268701662.a]
    have hinner : ⌈(7 * ((4 * k + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (k : ℤ) + 12 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have houter : ⌈(((14 * (k : ℤ) + 12 : ℤ) : ℚ) / 2)⌉ = 7 * (k : ℤ) + 6 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hfloor : ⌊(((28 * k + 25 : ℕ) : ℚ) / 4 + 1 / 2)⌋ = 7 * (k : ℤ) + 6 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hpos : (0 : ℚ) ≤ (((28 * k + 25 : ℕ) : ℚ) / 4) := by positivity
    rw [ha, hA, hlor_n]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hpos, hfloor, hinner, houter]

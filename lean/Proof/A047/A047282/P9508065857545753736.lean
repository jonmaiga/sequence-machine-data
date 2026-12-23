import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(n/3)+or(1, 2*n)` -/
theorem A047282.P9508065857545753736.correct : A047282.P9508065857545753736.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor : ∀ n : ℕ, Nat.lor 1 (2 * n) = 2 * n + 1 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
    | succ j =>
      have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ j := by positivity
        omega
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have hd1 : (2 * n) / 2 = n := by omega
      have hd2 : (2 * n + 1) / 2 = n := by omega
      simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
  have hlor_n : Nat.lor 1 (2 * n) = 2 * n + 1 := hlor n
  have ha : P9508065857545753736.a n = SequenceMachineLib.roundAway ((n : ℚ) / 3) + (Nat.lor 1 (2 * n) : ℤ) := by
    first | rfl | simp [P9508065857545753736.a]
  have hA : A047282 (n + 1) = (2 * ((n : ℤ) + 1) - 1) + ⌊((n : ℚ) + 1) / 3⌋ := by
    first | rfl | simp [A047282, A047282.P12566216436458773350.a]
  obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t : ℕ, n = 3 * t ∨ n = 3 * t + 1 ∨ n = 3 * t + 2 := ⟨n / 3, by omega⟩
  · rw [ha, hA, hlor_n]
    have hfr : SequenceMachineLib.roundAway (((3 * t : ℕ) : ℚ) / 3) = (t : ℤ) := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity)]
      have e : (((3 * t : ℕ) : ℚ) / 3) + 1 / 2 = (t : ℚ) + 1 / 2 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hff : ⌊((((3 * t : ℕ) : ℚ) + 1) / 3)⌋ = (t : ℤ) := by
      have e : ((((3 * t : ℕ) : ℚ) + 1) / 3) = (t : ℚ) + 1 / 3 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfr, hff]
    push_cast
    ring
  · rw [ha, hA, hlor_n]
    have hfr : SequenceMachineLib.roundAway (((3 * t + 1 : ℕ) : ℚ) / 3) = (t : ℤ) := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity)]
      have e : (((3 * t + 1 : ℕ) : ℚ) / 3) + 1 / 2 = (t : ℚ) + 5 / 6 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hff : ⌊((((3 * t + 1 : ℕ) : ℚ) + 1) / 3)⌋ = (t : ℤ) := by
      have e : ((((3 * t + 1 : ℕ) : ℚ) + 1) / 3) = (t : ℚ) + 2 / 3 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfr, hff]
    push_cast
    ring
  · rw [ha, hA, hlor_n]
    have hfr : SequenceMachineLib.roundAway (((3 * t + 2 : ℕ) : ℚ) / 3) = (t : ℤ) + 1 := by
      unfold SequenceMachineLib.roundAway
      rw [if_pos (by positivity)]
      have e : (((3 * t + 2 : ℕ) : ℚ) / 3) + 1 / 2 = (t : ℚ) + 7 / 6 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hff : ⌊((((3 * t + 2 : ℕ) : ℚ) + 1) / 3)⌋ = (t : ℤ) + 1 := by
      have e : ((((3 * t + 2 : ℕ) : ℚ) + 1) / 3) = (t : ℚ) + 1 := by push_cast; ring
      rw [e, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfr, hff]
    push_cast
    ring

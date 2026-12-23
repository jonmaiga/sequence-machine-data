import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, n)/6+n)` -/
theorem A047310.P11326951779470483562.correct : A047310.P11326951779470483562.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← hsucc, Nat.testBit_lor, hsucc a j, hsucc b j, Nat.testBit_lor]
  have hlor : ∀ n : ℕ, Nat.lor 1 n = 2 * (n / 2) + 1 := by
    intro n
    obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    · subst hk
      have hd : (2 * k) / 2 = k := by omega
      rw [hd]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
      | succ j =>
          have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
            rw [pow_succ]
            have hpos : 0 < (2 : ℕ) ^ j := by positivity
            omega
          have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hd1 : (2 * k) / 2 = k := by omega
          have hd2 : (2 * k + 1) / 2 = k := by omega
          simp [Nat.testBit_lor, h1, hsucc, hd1, hd2, hdiv_lor]
    · subst hk
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [hd]
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
          have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
      | succ j =>
          have hlt : (1 : ℕ) < 2 ^ (j + 1) := by
            rw [pow_succ]
            have hpos : 0 < (2 : ℕ) ^ j := by positivity
            omega
          have h1 : Nat.testBit 1 (j + 1) = false := by first | exact Nat.testBit_one_succ j | simp [Nat.testBit_one] | simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hd2 : (2 * k + 1) / 2 = k := by omega
          simp [Nat.testBit_lor, h1, hsucc, hd2, hdiv_lor]
  have ha : P11326951779470483562.a n = SequenceMachineLib.roundAway ((Nat.lor 1 n : ℚ) / 6 + (n : ℚ)) := by
    first | rfl | simp [P11326951779470483562.a]
  have hA : A047310 (n + 1) = (n + 1 : ℤ) + ⌊((n : ℤ) - 2 : ℚ) / 6⌋ := by
    first | rfl | simp [A047310, A047310.P10678796183830068591.a]
  obtain ⟨k, r, hr, hn⟩ : ∃ k r : ℕ, r < 6 ∧ n = 6 * k + r := ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hn
  rw [ha, hA]
  unfold SequenceMachineLib.roundAway
  rw [if_pos (by positivity : (0 : ℚ) ≤ (Nat.lor 1 (6 * k + r) : ℚ) / 6 + ((6 * k + r : ℕ) : ℚ))]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with h | h | h | h | h | h
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 0) = 6 * k + 1 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 0) : ℚ) = 6 * (k : ℚ) + 1 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 0 : ℕ) : ℚ) = 6 * (k : ℚ) := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 0) : ℚ) / 6 + ((6 * k + 0 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 0 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 1) = 6 * k + 1 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 1) : ℚ) = 6 * (k : ℚ) + 1 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 1 : ℕ) : ℚ) = 6 * (k : ℚ) + 1 := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 1) : ℚ) / 6 + ((6 * k + 1 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 1 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 2) = 6 * k + 3 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 2) : ℚ) = 6 * (k : ℚ) + 3 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 2 : ℕ) : ℚ) = 6 * (k : ℚ) + 2 := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 2) : ℚ) / 6 + ((6 * k + 2 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) + 3 := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 2 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 3) = 6 * k + 3 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 3) : ℚ) = 6 * (k : ℚ) + 3 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 3 : ℕ) : ℚ) = 6 * (k : ℚ) + 3 := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 3) : ℚ) / 6 + ((6 * k + 3 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) + 4 := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 3 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 4) = 6 * k + 5 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 4) : ℚ) = 6 * (k : ℚ) + 5 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 4 : ℕ) : ℚ) = 6 * (k : ℚ) + 4 := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 4) : ℚ) / 6 + ((6 * k + 4 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 4 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring
  · subst h
    have hL_eq : Nat.lor 1 (6 * k + 5) = 6 * k + 5 := by rw [hlor]; omega
    have hLQ : (Nat.lor 1 (6 * k + 5) : ℚ) = 6 * (k : ℚ) + 5 := by rw [hL_eq]; push_cast; ring
    have hnQ : ((6 * k + 5 : ℕ) : ℚ) = 6 * (k : ℚ) + 5 := by push_cast; ring
    have hf1 : ⌊(Nat.lor 1 (6 * k + 5) : ℚ) / 6 + ((6 * k + 5 : ℕ) : ℚ) + 1 / 2⌋ = 7 * (k : ℤ) + 6 := by
      rw [Int.floor_eq_iff, hLQ, hnQ]; push_cast; constructor <;> linarith
    have hf2 : ⌊(((6 * k + 5 : ℕ) : ℤ) - 2 : ℚ) / 6⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hf1, hf2]; push_cast; ring

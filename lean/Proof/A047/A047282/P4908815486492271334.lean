import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(n/3)+xor(1, 2*n)` -/
theorem A047282.P4908815486492271334.correct : A047282.P4908815486492271334.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    show (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have s1 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx : Nat.xor 1 (2 * n) = 2 * n + 1 := hx_even n
  have hfloor : ⌊(n : ℚ) / 3 + 1 / 2⌋ = ⌊((n : ℚ) + 1) / 3⌋ := by
    have hex : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r :=
      ⟨n / 3, n % 3, Nat.mod_lt n (show 0 < 3 by norm_num), by omega⟩
    obtain ⟨q, r, hrlt, hn⟩ := hex
    have hrcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrcases with rfl | rfl | rfl
    · have hnQ : (n : ℚ) = 3 * (q : ℚ) := by exact_mod_cast hn
      have e1 : ⌊(n : ℚ) / 3 + 1 / 2⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      have e2 : ⌊((n : ℚ) + 1) / 3⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      rw [e1, e2]
    · have hnQ : (n : ℚ) = 3 * (q : ℚ) + 1 := by exact_mod_cast hn
      have e1 : ⌊(n : ℚ) / 3 + 1 / 2⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      have e2 : ⌊((n : ℚ) + 1) / 3⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      rw [e1, e2]
    · have hnQ : (n : ℚ) = 3 * (q : ℚ) + 2 := by exact_mod_cast hn
      have e1 : ⌊(n : ℚ) / 3 + 1 / 2⌋ = (q : ℤ) + 1 := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      have e2 : ⌊((n : ℚ) + 1) / 3⌋ = (q : ℤ) + 1 := by
        rw [Int.floor_eq_iff, hnQ]
        constructor <;> push_cast <;> linarith
      rw [e1, e2]
  simp only [A047282.P4908815486492271334.a, A047282, A047282.P12566216436458773350.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hx]
  have hround : SequenceMachineLib.roundAway ((n : ℚ) / 3) = ⌊(n : ℚ) / 3 + 1 / 2⌋ := by
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℚ) ≤ (n : ℚ) / 3 by positivity)]
  rw [hround, hfloor]
  push_cast
  ring

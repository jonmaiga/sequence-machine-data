import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(1, 2*n)-n/4)` -/
theorem A047329.P17748166053382104760.correct : A047329.P17748166053382104760.Spec := by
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
  have hf : ∀ k : ℕ, P17748166053382104760.a k = ⌊7 * (k : ℚ) / 4 + 3 / 2⌋ := by
    intro k
    have hnonneg : (0 : ℚ) ≤ ((2 * k + 1 : ℕ) : ℚ) - (k : ℚ) / 4 := by
      have hk : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.zero_le k
      push_cast
      nlinarith
    simp only [P17748166053382104760.a, SequenceMachineLib.memo_apply]
    rw [hx_even k]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnonneg]
    congr 1
    push_cast
    ring
  have hB0 : A047329.P9670378678923019251.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    decide
  have hB1 : A047329.P9670378678923019251.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    decide
  have hB2 : A047329.P9670378678923019251.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    decide
  have hB3 : A047329.P9670378678923019251.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    decide
  have hB4 : A047329.P9670378678923019251.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    decide
  have hrec_f : ∀ n : ℕ, 5 ≤ n → P17748166053382104760.a n = P17748166053382104760.a (n - 1) + P17748166053382104760.a (n - 4) - P17748166053382104760.a (n - 5) := by
    intro n hn
    have e4 : 7 * ((n - 4 : ℕ) : ℚ) / 4 + 3 / 2 = (7 * (n : ℚ) / 4 + 3 / 2) - ((7 : ℤ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have e5 : 7 * ((n - 5 : ℕ) : ℚ) / 4 + 3 / 2 = (7 * ((n - 1 : ℕ) : ℚ) / 4 + 3 / 2) - ((7 : ℤ) : ℚ) := by
      rw [Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)]
      push_cast
      ring
    have hfloor4 : ⌊7 * ((n - 4 : ℕ) : ℚ) / 4 + 3 / 2⌋ = ⌊7 * (n : ℚ) / 4 + 3 / 2⌋ - 7 := by
      rw [e4, Int.floor_sub_intCast]
    have hfloor5 : ⌊7 * ((n - 5 : ℕ) : ℚ) / 4 + 3 / 2⌋ = ⌊7 * ((n - 1 : ℕ) : ℚ) / 4 + 3 / 2⌋ - 7 := by
      rw [e5, Int.floor_sub_intCast]
    rw [hf n, hf (n - 1), hf (n - 4), hf (n - 5)]
    omega
  have key : ∀ n : ℕ, P17748166053382104760.a n = A047329.P9670378678923019251.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;> simp only [hf, hB0, hB1, hB2, hB3, hB4] <;> first | norm_num | decide
    · have hn5 : 5 ≤ n := by omega
      have hBstep : A047329.P9670378678923019251.a n = A047329.P9670378678923019251.a (n - 1) + A047329.P9670378678923019251.a (n - 4) - A047329.P9670378678923019251.a (n - 5) := by
        have hle : ([1, 3, 5, 6, 8] : List ℤ).length ≤ n := by
          simp only [List.length_cons, List.length_nil]
          omega
        have hstep := SequenceMachineLib.rec_of_le (α := ℤ) ([1, 3, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hle
        have hlt1 : n - 1 < n := by omega
        have hlt4 : n - 4 < n := by omega
        have hlt5 : n - 5 < n := by omega
        simp only [A047329.P9670378678923019251.a]
        rw [hstep]
        simp [hlt1, hlt4, hlt5]
      rw [hrec_f n hn5, hBstep, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
  intro n
  rw [key n]
  simp only [A047329, Nat.add_sub_cancel]

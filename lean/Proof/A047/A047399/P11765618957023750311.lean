import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(2, 8*n)/3)` -/
theorem A047399.P11765618957023750311.correct : A047399.P11765618957023750311.Spec := by
  intro n
  have hlor : Nat.lor 2 (8 * n) = 8 * n + 2 := by
    have hd_a : (8 * n) / 2 = 4 * n := by omega
    have hd_b : (8 * n + 2) / 2 = 4 * n + 1 := by omega
    have hd_c : (4 * n) / 2 = 2 * n := by omega
    have hd_d : (4 * n + 1) / 2 = 2 * n := by omega
    have hm_a : (8 * n) % 2 = 0 := by omega
    have hm_b : (8 * n + 2) % 2 = 0 := by omega
    have hm_c : (4 * n) % 2 = 0 := by omega
    have hm_d : (4 * n + 1) % 2 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 2 (8 * n) = 2 ||| (8 * n) from rfl, Nat.testBit_lor]
    rcases i with _ | _ | k
    · simp [Nat.testBit_zero, hm_a, hm_b]
    · simp [Nat.testBit_succ, Nat.testBit_zero, hd_a, hd_b, hm_c, hm_d]
    · simp [Nat.testBit_succ, hd_a, hd_b, hd_c, hd_d]
  have hleft : P11765618957023750311.a n = ⌊(((8 * n + 2 : ℕ) : ℚ)) / 3⌋ := by
    simp only [P11765618957023750311.a, SequenceMachineLib.memo_apply, hlor]
  have hright : A047399 (n + 1) = (3 * (n : ℤ)) - ⌊(n : ℚ) / 3⌋ := by
    have hn1 : n + 1 - 1 = n := by omega
    simp only [A047399, A047399.P14141221754204852956.a,
      SequenceMachineLib.memo_apply, hn1]
  have hr0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
  have hr2 : ((n % 3 : ℕ) : ℚ) ≤ 2 := by
    have h : n % 3 ≤ 2 := by omega
    exact_mod_cast h
  have hr_lt : ((n % 3 : ℕ) : ℚ) < 3 := by
    have h : n % 3 < 3 := by omega
    exact_mod_cast h
  have hn_eq : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
    have h : n / 3 * 3 + n % 3 = n := by omega
    have hq : (((n / 3 * 3 + n % 3 : ℕ)) : ℚ) = (n : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hn_eq2 : (((8 * n + 2 : ℕ)) : ℚ) =
      24 * ((n / 3 : ℕ) : ℚ) + 8 * ((n % 3 : ℕ) : ℚ) + 2 := by
    have h : 8 * n + 2 = 24 * (n / 3) + 8 * (n % 3) + 2 := by omega
    have hq : (((8 * n + 2 : ℕ)) : ℚ) =
        ((24 * (n / 3) + 8 * (n % 3) + 2 : ℕ) : ℚ) := by exact_mod_cast h
    rw [hq]; push_cast; ring
  have hfloor_n : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [hn_eq]
      linarith [hr0]
    · rw [hn_eq]
      linarith [hr_lt]
  have hcast : (((8 * (n / 3) + 3 * (n % 3) : ℕ)) : ℚ) =
      8 * ((n / 3 : ℕ) : ℚ) + 3 * ((n % 3 : ℕ) : ℚ) := by
    push_cast
    ring
  have hfloor_left : ⌊(((8 * n + 2 : ℕ) : ℚ)) / 3⌋ =
      ((8 * (n / 3) + 3 * (n % 3) : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [hcast, hn_eq2]
      linarith [hr2]
    · rw [hcast, hn_eq2]
      linarith [hr0]
  rw [hleft, hright, hfloor_left, hfloor_n]
  push_cast
  omega

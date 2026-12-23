import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*n-xor(1, n)/4)` -/
theorem A047285.P4561326481463487262.correct : A047285.P4561326481463487262.Spec := by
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
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    show (1 ^^^ (2 * k + 1)) = 2 * k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k + 1) / 2 = k := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have s1 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hform0 : ∀ m : ℕ, P4561326481463487262.a (4 * m) = 7 * (m : ℤ) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hx0 : Nat.xor 1 0 = 1 := by decide
      norm_num [P4561326481463487262.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway, hx0]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hx : Nat.xor 1 (4 * (k + 1)) = 4 * (k + 1) + 1 := by
        have hx := hx_even (2 * (k + 1))
        have e : 2 * (2 * (k + 1)) = 4 * (k + 1) := by ring
        rw [e] at hx
        exact hx
      have hmQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
      simp only [P4561326481463487262.a, SequenceMachineLib.memo_apply]
      rw [hx]
      unfold SequenceMachineLib.roundAway
      split_ifs with hnn
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> nlinarith
      · exfalso
        apply hnn
        push_cast
        nlinarith
  have hform1 : ∀ m : ℕ, P4561326481463487262.a (4 * m + 1) = 7 * (m : ℤ) + 2 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 1) = 4 * m := by
      have hx := hx_odd (2 * m)
      have e1 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      have e2 : 2 * (2 * m) = 4 * m := by ring
      rw [e1, e2] at hx
      exact hx
    have hmQ : (0 : ℚ) ≤ (m : ℚ) := by positivity
    simp only [P4561326481463487262.a, SequenceMachineLib.memo_apply]
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    · exfalso
      apply hnn
      push_cast
      nlinarith
  have hform2 : ∀ m : ℕ, P4561326481463487262.a (4 * m + 2) = 7 * (m : ℤ) + 3 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 2) = 4 * m + 3 := by
      have h := hx_even (2 * m + 1)
      have e1 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      rw [e1] at h
      omega
    have hmQ : (0 : ℚ) ≤ (m : ℚ) := by positivity
    simp only [P4561326481463487262.a, SequenceMachineLib.memo_apply]
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    · exfalso
      apply hnn
      push_cast
      nlinarith
  have hform3 : ∀ m : ℕ, P4561326481463487262.a (4 * m + 3) = 7 * (m : ℤ) + 6 := by
    intro m
    have hx : Nat.xor 1 (4 * m + 3) = 4 * m + 2 := by
      have hx := hx_odd (2 * m + 1)
      have e1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
      have e2 : 2 * (2 * m + 1) = 4 * m + 2 := by ring
      rw [e1, e2] at hx
      exact hx
    have hmQ : (0 : ℚ) ≤ (m : ℚ) := by positivity
    simp only [P4561326481463487262.a, SequenceMachineLib.memo_apply]
    rw [hx]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> nlinarith
    · exfalso
      apply hnn
      push_cast
      nlinarith
  have hb0 : A047285.P368478031323496740.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < ([0, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047285.P368478031323496740.a] using h
  have hb1 : A047285.P368478031323496740.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < ([0, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047285.P368478031323496740.a] using h
  have hb2 : A047285.P368478031323496740.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < ([0, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047285.P368478031323496740.a] using h
  have hb3 : A047285.P368478031323496740.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < ([0, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047285.P368478031323496740.a] using h
  have hb4 : A047285.P368478031323496740.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < ([0, 2, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047285.P368478031323496740.a] using h
  have key : ∀ n : ℕ, P4561326481463487262.a n = A047285.P368478031323496740.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn5 : n < 5
      · interval_cases n
        · rw [hb0]
          simpa using hform0 0
        · rw [hb1]
          simpa using hform1 0
        · rw [hb2]
          simpa using hform2 0
        · rw [hb3]
          simpa using hform3 0
        · rw [hb4]
          simpa using hform0 1
      · have hrec : A047285.P368478031323496740.a n = A047285.P368478031323496740.a (n - 1) + A047285.P368478031323496740.a (n - 4) - A047285.P368478031323496740.a (n - 5) := by
          have hlen : ([0, 2, 3, 6, 7] : List ℤ).length ≤ n := by
            simp only [List.length_cons, List.length_nil]
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          have h1lt : n - 1 < n := by omega
          have h4lt : n - 4 < n := by omega
          have h5lt : n - 5 < n := by omega
          simpa [A047285.P368478031323496740.a, h1lt, h4lt, h5lt] using h
        rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * (k + 2) := ⟨n / 4 - 2, by omega⟩
          have e1 : 4 * (k + 2) - 1 = 4 * (k + 1) + 3 := by omega
          have e2 : 4 * (k + 2) - 4 = 4 * (k + 1) := by omega
          have e3 : 4 * (k + 2) - 5 = 4 * k + 3 := by omega
          rw [e1, e2, e3, hform0 (k + 2), hform3 (k + 1), hform0 (k + 1), hform3 k]
          push_cast
          ring
        · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * (k + 1) + 1 := ⟨n / 4 - 1, by omega⟩
          have e1 : 4 * (k + 1) + 1 - 1 = 4 * (k + 1) := by omega
          have e2 : 4 * (k + 1) + 1 - 4 = 4 * k + 1 := by omega
          have e3 : 4 * (k + 1) + 1 - 5 = 4 * k := by omega
          rw [e1, e2, e3, hform1 (k + 1), hform0 (k + 1), hform1 k, hform0 k]
          push_cast
          ring
        · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * (k + 1) + 2 := ⟨n / 4 - 1, by omega⟩
          have e1 : 4 * (k + 1) + 2 - 1 = 4 * (k + 1) + 1 := by omega
          have e2 : 4 * (k + 1) + 2 - 4 = 4 * k + 2 := by omega
          have e3 : 4 * (k + 1) + 2 - 5 = 4 * k + 1 := by omega
          rw [e1, e2, e3, hform2 (k + 1), hform1 (k + 1), hform2 k, hform1 k]
          push_cast
          ring
        · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * (k + 1) + 3 := ⟨n / 4 - 1, by omega⟩
          have e1 : 4 * (k + 1) + 3 - 1 = 4 * (k + 1) + 2 := by omega
          have e2 : 4 * (k + 1) + 3 - 4 = 4 * k + 3 := by omega
          have e3 : 4 * (k + 1) + 3 - 5 = 4 * k + 2 := by omega
          rw [e1, e2, e3, hform3 (k + 1), hform2 (k + 1), hform3 k, hform2 k]
          push_cast
          ring
  rw [key n]
  simp [A047285]

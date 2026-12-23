import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(2, n)/4+n)` -/
theorem A047201.P3582231990716175447.correct : A047201.P3582231990716175447.Spec := by
  intro n
  have hlor0 : ∀ k : ℕ, Nat.lor 2 (4 * k) = 4 * k + 2 := by
    intro k
    have hd1 : (4 * k) / 2 = 2 * k := by omega
    have hd2 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    have hd3 : (4 * k) / 2 / 2 = k := by omega
    have hd4 : (4 * k + 2) / 2 / 2 = k := by omega
    have he1 : ¬ Odd (4 * k) := by
      rintro ⟨t, ht⟩
      omega
    have he2 : ¬ Odd (4 * k + 2) := by
      rintro ⟨t, ht⟩
      omega
    have he3 : ¬ Odd (2 * k) := by
      rintro ⟨t, ht⟩
      omega
    have he4 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm1 : (4 * k) % 2 = 0 := by omega
    have hm2 : (4 * k + 2) % 2 = 0 := by omega
    have hm3 : (2 * k) % 2 = 0 := by omega
    have hm4 : (2 * k + 1) % 2 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero, he1, he2, hm1, hm2]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ, hd1, hd2]
            simp [Nat.testBit_zero, he3, he4, hm3, hm4]
        | succ j =>
            simp only [Nat.testBit_succ, hd3, hd4]
            simp
  have hlor1 : ∀ k : ℕ, Nat.lor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    have hd1 : (4 * k + 1) / 2 = 2 * k := by omega
    have hd2 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    have hd3 : (4 * k + 1) / 2 / 2 = k := by omega
    have hd4 : (4 * k + 3) / 2 / 2 = k := by omega
    have he1 : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
    have he2 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
    have he3 : ¬ Odd (2 * k) := by
      rintro ⟨t, ht⟩
      omega
    have he4 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm1 : (4 * k + 1) % 2 = 1 := by omega
    have hm2 : (4 * k + 3) % 2 = 1 := by omega
    have hm3 : (2 * k) % 2 = 0 := by omega
    have hm4 : (2 * k + 1) % 2 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 1)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero, he1, he2, hm1, hm2]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ, hd1, hd2]
            simp [Nat.testBit_zero, he3, he4, hm3, hm4]
        | succ j =>
            simp only [Nat.testBit_succ, hd3, hd4]
            simp
  have hlor2 : ∀ k : ℕ, Nat.lor 2 (4 * k + 2) = 4 * k + 2 := by
    intro k
    have hd1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
    have hd2 : (4 * k + 2) / 2 / 2 = k := by omega
    have he1 : ¬ Odd (4 * k + 2) := by
      rintro ⟨t, ht⟩
      omega
    have he2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm1 : (4 * k + 2) % 2 = 0 := by omega
    have hm2 : (2 * k + 1) % 2 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 2)).testBit i = (4 * k + 2).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero, he1, hm1]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ, hd1]
            simp [Nat.testBit_zero, he2, hm2]
        | succ j =>
            simp only [Nat.testBit_succ, hd2]
            simp
  have hlor3 : ∀ k : ℕ, Nat.lor 2 (4 * k + 3) = 4 * k + 3 := by
    intro k
    have hd1 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
    have hd2 : (4 * k + 3) / 2 / 2 = k := by omega
    have he1 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
    have he2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm1 : (4 * k + 3) % 2 = 1 := by omega
    have hm2 : (2 * k + 1) % 2 = 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| (4 * k + 3)).testBit i = (4 * k + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero, he1, hm1]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ, hd1]
            simp [Nat.testBit_zero, he2, hm2]
        | succ j =>
            simp only [Nat.testBit_succ, hd2]
            simp
  obtain ⟨q, r, hn, hr⟩ : ∃ q r, n = 4 * q + r ∧ r < 4 :=
    ⟨n / 4, n % 4, by omega, by omega⟩
  subst hn
  interval_cases r
  · simp only [Nat.add_zero]
    simp only [P3582231990716175447.a, A047201, P7922111329250007855.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor0 q]
    have hx : (0 : ℚ) ≤ (((4 * q + 2 : ℕ) : ℚ) / 4 + ((4 * q : ℕ) : ℚ)) := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx]
    trans (5 * (q : ℤ) + 1)
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      trans (((4 * q : ℕ) : ℤ) + ((q : ℤ) + 1))
      · refine congrArg (fun y : ℤ => ((4 * q : ℕ) : ℤ) + y) ?_
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · push_cast
        ring
  · simp only [P3582231990716175447.a, A047201, P7922111329250007855.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor1 q]
    have hx : (0 : ℚ) ≤ (((4 * q + 3 : ℕ) : ℚ) / 4 + ((4 * q + 1 : ℕ) : ℚ)) := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx]
    trans (5 * (q : ℤ) + 2)
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      trans (((4 * q + 1 : ℕ) : ℤ) + ((q : ℤ) + 1))
      · refine congrArg (fun y : ℤ => ((4 * q + 1 : ℕ) : ℤ) + y) ?_
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · push_cast
        ring
  · simp only [P3582231990716175447.a, A047201, P7922111329250007855.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor2 q]
    have hx : (0 : ℚ) ≤ (((4 * q + 2 : ℕ) : ℚ) / 4 + ((4 * q + 2 : ℕ) : ℚ)) := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx]
    trans (5 * (q : ℤ) + 3)
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      trans (((4 * q + 2 : ℕ) : ℤ) + ((q : ℤ) + 1))
      · refine congrArg (fun y : ℤ => ((4 * q + 2 : ℕ) : ℤ) + y) ?_
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · push_cast
        ring
  · simp only [P3582231990716175447.a, A047201, P7922111329250007855.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hlor3 q]
    have hx : (0 : ℚ) ≤ (((4 * q + 3 : ℕ) : ℚ) / 4 + ((4 * q + 3 : ℕ) : ℚ)) := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx]
    trans (5 * (q : ℤ) + 4)
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    · symm
      trans (((4 * q + 3 : ℕ) : ℤ) + ((q : ℤ) + 1))
      · refine congrArg (fun y : ℤ => ((4 * q + 3 : ℕ) : ℤ) + y) ?_
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · push_cast
        ring

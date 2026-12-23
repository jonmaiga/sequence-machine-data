import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(3, 6*n)/2)` -/
theorem A047243.P6460119874860407164.correct : A047243.P6460119874860407164.Spec := by
  intro n
  have hb0 : P5660519100337839406.a 0 = 2 := by
    simp [P5660519100337839406.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P5660519100337839406.a 1 = 3 := by
    simp [P5660519100337839406.a, SequenceMachineLib.rec_of_lt]
  have hstep : ∀ k, 2 ≤ k → P5660519100337839406.a k = P5660519100337839406.a (k - 2) + 6 := by
    intro k hk
    simp only [P5660519100337839406.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hk)]
    simp [show k - 2 < k by omega]
  have hb : ∀ k, P5660519100337839406.a k = 3 * k + (if k % 2 = 0 then 2 else 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · rw [hb0]
          norm_num
        · rw [hb1]
          norm_num
      · have hk2 : 2 ≤ k := by omega
        rw [hstep k hk2, ih (k - 2) (by omega)]
        have hpar : (k - 2) % 2 = k % 2 := by omega
        rw [hpar]
        split_ifs with hp <;> omega
  have hxorA : ∀ m, Nat.xor 3 (4 * m) = 4 * m + 3 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      cases i with
      | zero =>
        have ht3 : Nat.testBit 3 1 = true := by decide
        have ht1 : Nat.testBit (4 * m) 1 = false := by
          rw [Nat.testBit_succ, show (4 * m) / 2 = 2 * m by omega]
          simp <;> omega
        have ht2 : Nat.testBit (4 * m + 3) 1 = true := by
          rw [Nat.testBit_succ, show (4 * m + 3) / 2 = 2 * m + 1 by omega]
          simp <;> omega
        simp [Nat.testBit_xor, ht3, ht1, ht2]
      | succ i =>
        have ht3 : Nat.testBit 3 (i + 1 + 1) = false := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          simp
        have ht1 : Nat.testBit (4 * m) (i + 1 + 1) = Nat.testBit m i := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * m) / 2 / 2 = m by omega]
        have ht2 : Nat.testBit (4 * m + 3) (i + 1 + 1) = Nat.testBit m i := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * m + 3) / 2 / 2 = m by omega]
        simp [Nat.testBit_xor, ht3, ht1, ht2]
  have hxorB : ∀ m, Nat.xor 3 (4 * m + 2) = 4 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      cases i with
      | zero =>
        have ht3 : Nat.testBit 3 1 = true := by decide
        have ht1 : Nat.testBit (4 * m + 2) 1 = true := by
          rw [Nat.testBit_succ, show (4 * m + 2) / 2 = 2 * m + 1 by omega]
          simp <;> omega
        have ht2 : Nat.testBit (4 * m + 1) 1 = false := by
          rw [Nat.testBit_succ, show (4 * m + 1) / 2 = 2 * m by omega]
          simp <;> omega
        simp [Nat.testBit_xor, ht3, ht1, ht2]
      | succ i =>
        have ht3 : Nat.testBit 3 (i + 1 + 1) = false := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          simp
        have ht1 : Nat.testBit (4 * m + 2) (i + 1 + 1) = Nat.testBit m i := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * m + 2) / 2 / 2 = m by omega]
        have ht2 : Nat.testBit (4 * m + 1) (i + 1 + 1) = Nat.testBit m i := by
          rw [Nat.testBit_succ, Nat.testBit_succ, show (4 * m + 1) / 2 / 2 = m by omega]
        simp [Nat.testBit_xor, ht3, ht1, ht2]
  have hpar : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
    refine ⟨n / 2, ?_⟩
    omega
  obtain ⟨k, hk | hk⟩ := hpar
  · subst hk
    have hb2k : ((P5660519100337839406.a (2 * k) : ℕ) : ℤ) = 6 * (k : ℤ) + 2 := by
      rw [hb (2 * k), if_pos (show (2 * k) % 2 = 0 by omega)]
      push_cast
      ring
    have hxnonneg : (0 : ℚ) ≤ ((Nat.xor 3 (6 * (2 * k)) : ℚ) / 2) := by positivity
    have hxor : Nat.xor 3 (6 * (2 * k)) = 12 * k + 3 := by
      have h := hxorA (3 * k)
      have e1 : 6 * (2 * k) = 4 * (3 * k) := by ring
      have e2 : 4 * (3 * k) + 3 = 12 * k + 3 := by ring
      rw [e1, h, e2]
    simp only [P6460119874860407164.a, A047243, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hb2k]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hxnonneg, hxor]
    have heq : (((12 * k + 3 : ℕ) : ℚ) / 2 + 1 / 2) = ((6 * (k : ℤ) + 2 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_intCast]
  · subst hk
    have hbodd : ((P5660519100337839406.a (2 * k + 1) : ℕ) : ℤ) = 6 * (k : ℤ) + 3 := by
      rw [hb (2 * k + 1), if_neg (show ¬ ((2 * k + 1) % 2 = 0) by omega)]
      push_cast
      ring
    have hxnonneg : (0 : ℚ) ≤ ((Nat.xor 3 (6 * (2 * k + 1)) : ℚ) / 2) := by positivity
    have hxor : Nat.xor 3 (6 * (2 * k + 1)) = 12 * k + 5 := by
      have h := hxorB (3 * k + 1)
      have e1 : 6 * (2 * k + 1) = 4 * (3 * k + 1) + 2 := by ring
      have e2 : 4 * (3 * k + 1) + 1 = 12 * k + 5 := by ring
      rw [e1, h, e2]
    simp only [P6460119874860407164.a, A047243, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hbodd]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hxnonneg, hxor]
    have heq : (((12 * k + 5 : ℕ) : ℚ) / 2 + 1 / 2) = ((6 * (k : ℤ) + 3 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_intCast]

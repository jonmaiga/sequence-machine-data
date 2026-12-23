import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(n, -2)+3*(n+1)` -/
theorem A047398.P5731693497450634089.correct : A047398.P5731693497450634089.Spec := by
  unfold P5731693497450634089.Spec
  intro n
  simp only [P5731693497450634089.a, A047398, P3880250006736175098.a, SequenceMachineLib.memo_apply]
  have h : Int.land (n : ℤ) (-2) = ((2 * (n / 2) : ℕ) : ℤ) := by
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl]
    simp only [Int.land]
    norm_cast
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_ldiff]
      simp
    | succ i =>
      simp only [Nat.testBit_ldiff]
      simp [Nat.testBit, Nat.shiftRight]
      simp only [Nat.shiftRight_eq_div_pow]
      have key : n / 2 ^ (i + 1) = (2 * (n / 2)) / 2 ^ (i + 1) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hk : (2 * (n / 2)) / 2 = n / 2 := by omega
        rw [hk]
      have h1 : 1 / 2 ^ (i + 1) = 0 := by
        apply Nat.div_eq_of_lt
        rw [pow_succ']
        have hpos : 0 < 2 ^ i := by positivity
        omega
      rw [key, h1]
      simp
  rw [h]
  push_cast
  omega

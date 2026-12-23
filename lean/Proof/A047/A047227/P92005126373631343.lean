import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(3, n)/2+n-1)` -/
theorem A047227.P92005126373631343.correct : A047227.P92005126373631343.Spec := by
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor : ∀ k : ℕ, Nat.lor 3 k = 4 * (k / 4) + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : Nat.testBit (Nat.lor 3 k) 0 = true := by simp [Nat.testBit_lor]
      have h2 : Nat.testBit (4 * (k / 4) + 3) 0 = true := by
        have e : 4 * (k / 4) + 3 = 2 * (2 * (k / 4) + 1) + 1 := by ring
        rw [e]
        simp
      rw [h1, h2]
    | succ i =>
      cases i with
      | zero =>
        have d1 : (Nat.lor 3 k) / 2 = 1 ||| k / 2 := by simp [hdiv_lor]
        have d2 : (4 * (k / 4) + 3) / 2 = 2 * (k / 4) + 1 := by omega
        simp only [Nat.testBit_succ, d1, d2]
        have h1 : Nat.testBit (1 ||| k / 2) 0 = true := by simp [Nat.testBit_lor]
        have h2 : Nat.testBit (2 * (k / 4) + 1) 0 = true := by simp
        rw [h1, h2]
      | succ i =>
        have d1 : (Nat.lor 3 k) / 2 / 2 = k / 4 := by
          have h1 : (Nat.lor 3 k) / 2 = 1 ||| k / 2 := by simp [hdiv_lor]
          have e1 : (k / 2) / 2 = k / 4 := by omega
          simp [h1, hdiv_lor, e1]
        have d2 : (4 * (k / 4) + 3) / 2 / 2 = k / 4 := by omega
        simp only [Nat.testBit_succ, d1, d2]
  have hf : ∀ k, P92005126373631343.a k = (k : ℤ) + 2 * ((k / 4 : ℕ) : ℤ) + 1 := by
    intro k
    have hlor_k := hlor k
    generalize hq : k / 4 = q
    simp only [P92005126373631343.a, SequenceMachineLib.memo_apply]
    rw [hlor_k, hq, Int.ceil_eq_iff]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    constructor <;> linarith
  have hrec : ∀ k, 5 ≤ k →
      A047227.P11666463329436393676.a k =
        A047227.P11666463329436393676.a (k - 1) +
          A047227.P11666463329436393676.a (k - 4) -
          A047227.P11666463329436393676.a (k - 5) := by
    intro k hk
    have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ k := by simpa using hk
    simp only [A047227.P11666463329436393676.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
      if_pos (show k - 5 < k by omega)]
  have hb : ∀ k, A047227.P11666463329436393676.a k =
      (k : ℤ) + 2 * ((k / 4 : ℕ) : ℤ) + 1 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k <;>
        norm_num [A047227.P11666463329436393676.a, SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      rw [hrec k hk5, ih (k - 1) (by omega), ih (k - 4) (by omega),
        ih (k - 5) (by omega)]
      have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
        have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
        omega
      rcases hr with h | h | h | h <;> omega
  simp only [A047227, Nat.add_sub_cancel]
  rw [hf n, hb n]

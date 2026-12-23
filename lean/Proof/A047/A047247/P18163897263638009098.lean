import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(3, n)/2+n)` -/
theorem A047247.P18163897263638009098.correct : A047247.P18163897263638009098.Spec := by
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_or : ∀ k : ℕ, (3 ||| k) = 4 * (k / 4) + 3 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : Nat.testBit (3 ||| k) 0 = true := by simp [Nat.testBit_lor]
      have h2 : Nat.testBit (4 * (k / 4) + 3) 0 = true := by simp <;> omega
      rw [h1, h2]
    | succ i =>
      cases i with
      | zero =>
        have d1 : (3 ||| k) / 2 = 1 ||| (k / 2) := by simp [hdiv_lor]
        have d2 : (4 * (k / 4) + 3) / 2 = 2 * (k / 4) + 1 := by omega
        simp only [Nat.testBit_succ, d1, d2]
        have h1 : Nat.testBit (1 ||| (k / 2)) 0 = true := by simp [Nat.testBit_lor]
        have h2 : Nat.testBit (2 * (k / 4) + 1) 0 = true := by simp <;> omega
        rw [h1, h2]
      | succ j =>
        have d1 : ((3 ||| k) / 2) / 2 = k / 4 := by
          have e1 : (3 ||| k) / 2 = 1 ||| (k / 2) := by simp [hdiv_lor]
          rw [e1, hdiv_lor]
          simp <;> omega
        have d2 : ((4 * (k / 4) + 3) / 2) / 2 = k / 4 := by omega
        simp only [Nat.testBit_succ, d1, d2]
  have hlor : ∀ k : ℕ, Nat.lor 3 k = 4 * (k / 4) + 3 := fun k => hlor_or k
  have hb : ∀ m : ℕ, A047247.P1831666042334594370.a m =
      6 * (m / 4) + (m % 4) + 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [A047247.P1831666042334594370.a, SequenceMachineLib.rec_of_lt]
      · have hlen : ([2, 3, 4, 5] : List ℕ).length ≤ m := by
          show 4 ≤ m
          omega
        have hrec : A047247.P1831666042334594370.a m =
            A047247.P1831666042334594370.a (m - 4) + 6 := by
          simp only [A047247.P1831666042334594370.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp [show m - 4 < m by omega]
        rw [hrec, ih (m - 4) (by omega)]
        omega
  intro n
  obtain ⟨q, r, hn, hr⟩ : ∃ q r : ℕ, n = 4 * q + r ∧ r < 4 :=
    ⟨n / 4, n % 4, by omega, by omega⟩
  subst hn
  have hd : (4 * q + r) / 4 = q := by omega
  have hmod : (4 * q + r) % 4 = r := by omega
  simp only [P18163897263638009098.a, A047247, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hlor (4 * q + r), hb (4 * q + r), hd, hmod]
  have hc : ⌈(((4 * q + 3 : ℕ) : ℚ) / 2 + ((4 * q + r : ℕ) : ℚ))⌉ =
      ((6 * q + r + 2 : ℕ) : ℤ) := by
    interval_cases r <;> rw [Int.ceil_eq_iff] <;> push_cast <;> constructor <;> linarith
  rw [hc]

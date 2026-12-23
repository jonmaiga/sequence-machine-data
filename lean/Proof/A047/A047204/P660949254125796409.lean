import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(3, 2*n)+(n+1)/2)` -/
theorem A047204.P660949254125796409.correct : A047204.P660949254125796409.Spec := by
  have hlor : ∀ n : ℕ, Nat.lor 3 (2 * n) = 4 * (n / 2) + 3 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor] <;> omega
    | succ i =>
      cases i with
      | zero =>
        have hb : Nat.testBit (4 * (n / 2) + 3) 1 = true := by
          rw [← Nat.testBit_div_two]
          have e : (4 * (n / 2) + 3) / 2 = 2 * (n / 2) + 1 := by omega
          rw [e]
          simp <;> omega
        have h3 : Nat.testBit 3 1 = true := by decide
        simp [Nat.testBit_lor, hb, h3]
      | succ j =>
        have ha : Nat.testBit (2 * n) (j + 1 + 1) = Nat.testBit (n / 2) j := by
          rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
          have e : (2 * n) / 2 / 2 = n / 2 := by omega
          rw [e]
        have hb : Nat.testBit (4 * (n / 2) + 3) (j + 1 + 1) = Nat.testBit (n / 2) j := by
          rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
          have e : (4 * (n / 2) + 3) / 2 / 2 = n / 2 := by omega
          rw [e]
        have h3 : Nat.testBit 3 (j + 1 + 1) = false := by
          rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
          simp
        simp [Nat.testBit_lor, ha, hb, h3]
  have hL : ∀ n : ℕ, ⌊(Nat.lor 3 (2 * n) : ℚ) + (n + 1 : ℚ) / 2⌋ =
      5 * ((n / 2 : ℕ) : ℤ) + 3 + ((n % 2 : ℕ) : ℤ) := by
    intro n
    rw [hlor n, Int.floor_eq_iff]
    have hr : ((n % 2 : ℕ) : ℚ) ≤ 1 := by
      have h : n % 2 ≤ 1 := by omega
      exact_mod_cast h
    have hr0 : (0 : ℚ) ≤ ((n % 2 : ℕ) : ℚ) := by positivity
    have hn : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) + ((n % 2 : ℕ) : ℚ) := by
      have h : n = 2 * (n / 2) + n % 2 := by omega
      exact_mod_cast h
    constructor <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> linarith
  have hb0 : P10850442423767892952.a 0 = 3 := by
    have hlt : (0 : ℕ) < ([3] : List ℤ).length := by simp
    simp only [P10850442423767892952.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt] <;> simp
  have hrec : ∀ m : ℕ, 1 ≤ m →
      P10850442423767892952.a m = 5 * (m : ℤ) + 2 - P10850442423767892952.a (m - 1) := by
    intro m hm
    have hle : ([3] : List ℤ).length ≤ m := by simpa using hm
    have hlt : m - 1 < m := by omega
    simp only [P10850442423767892952.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [hlt] <;> push_cast <;> ring
  have key : ∀ n : ℕ, P660949254125796409.a n = P10850442423767892952.a n := by
    intro n
    induction n with
    | zero =>
      simp only [P660949254125796409.a, SequenceMachineLib.memo_apply]
      rw [hL 0, hb0]
      norm_num
    | succ n IH =>
      have hrecn := hrec (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hrecn
      simp only [P660949254125796409.a, SequenceMachineLib.memo_apply] at IH ⊢
      rw [hL n] at IH
      rw [hL (n + 1), hrecn, ← IH]
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        have e1 : (k + k + 1) / 2 = k := by omega
        have e2 : (k + k + 1) % 2 = 1 := by omega
        have e3 : (k + k) / 2 = k := by omega
        have e4 : (k + k) % 2 = 0 := by omega
        rw [e1, e2, e3, e4]
        push_cast
        ring
      · rw [hk]
        have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have e2 : (2 * k + 1 + 1) % 2 = 0 := by omega
        have e3 : (2 * k + 1) / 2 = k := by omega
        have e4 : (2 * k + 1) % 2 = 1 := by omega
        rw [e1, e2, e3, e4]
        push_cast
        ring
  intro n
  simp only [A047204, Nat.add_sub_cancel]
  exact key n

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 7*n)/4)` -/
theorem A047380.P5235844792767311578.correct : A047380.P5235844792767311578.Spec := by
  have hx_even : ∀ t : ℕ, Nat.xor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * t) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t) / 2 = t by omega]
      have ht2 : Nat.testBit (2 * t + 1) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hx_odd : ∀ t : ℕ, Nat.xor 1 (2 * t + 1) = 2 * t := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * t + 1) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega]
      have ht2 : Nat.testBit (2 * t) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t) / 2 = t by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hF0 : ∀ k : ℕ, ⌈(Nat.xor 1 (7 * (4 * k)) : ℚ) / 4⌉ = 7 * (k : ℤ) + 1 := by
    intro k
    have hx : Nat.xor 1 (7 * (4 * k)) = 28 * k + 1 := by
      have h1 : 7 * (4 * k) = 2 * (14 * k) := by ring
      rw [h1, hx_even (14 * k)]
      ring
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF1 : ∀ k : ℕ, ⌈(Nat.xor 1 (7 * (4 * k + 1)) : ℚ) / 4⌉ = 7 * (k : ℤ) + 2 := by
    intro k
    have hx : Nat.xor 1 (7 * (4 * k + 1)) = 28 * k + 6 := by
      have h1 : 7 * (4 * k + 1) = 2 * (14 * k + 3) + 1 := by ring
      rw [h1, hx_odd (14 * k + 3)]
      ring
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF2 : ∀ k : ℕ, ⌈(Nat.xor 1 (7 * (4 * k + 2)) : ℚ) / 4⌉ = 7 * (k : ℤ) + 4 := by
    intro k
    have hx : Nat.xor 1 (7 * (4 * k + 2)) = 28 * k + 15 := by
      have h1 : 7 * (4 * k + 2) = 2 * (14 * k + 7) := by ring
      rw [h1, hx_even (14 * k + 7)]
      ring
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hF3 : ∀ k : ℕ, ⌈(Nat.xor 1 (7 * (4 * k + 3)) : ℚ) / 4⌉ = 7 * (k : ℤ) + 5 := by
    intro k
    have hx : Nat.xor 1 (7 * (4 * k + 3)) = 28 * k + 20 := by
      have h1 : 7 * (4 * k + 3) = 2 * (14 * k + 10) + 1 := by ring
      rw [h1, hx_odd (14 * k + 10)]
      ring
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have key : ∀ n : ℕ, ⌈(Nat.xor 1 (7 * n) : ℚ) / 4⌉ =
      SequenceMachineLib.rec [1, 2, 4, 5, 8]
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;> norm_num [SequenceMachineLib.rec_of_lt]
      · push_neg at hn5
        have h1 : n - 1 < n := by omega
        have h4 : n - 4 < n := by omega
        have h5 : n - 5 < n := by omega
        rw [SequenceMachineLib.rec_of_le _ _ hn5]
        dsimp only
        rw [if_pos h1, if_pos h4, if_pos h5,
          ← ih (n - 1) h1, ← ih (n - 4) h4, ← ih (n - 5) h5]
        obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r + 5 := by
          refine ⟨(n - 5) / 4, (n - 5) % 4, Nat.mod_lt _ (by norm_num), ?_⟩
          omega
        interval_cases r
        · have e0 : 4 * k + 0 + 5 = 4 * (k + 1) + 1 := by ring
          have e1 : 4 * k + 0 + 5 - 1 = 4 * (k + 1) := by omega
          have e4 : 4 * k + 0 + 5 - 4 = 4 * k + 1 := by omega
          have e5 : 4 * k + 0 + 5 - 5 = 4 * k := by omega
          rw [e1, e4, e5, e0, hF1 (k + 1), hF0 (k + 1), hF1 k, hF0 k]
          push_cast
          ring
        · have e0 : 4 * k + 1 + 5 = 4 * (k + 1) + 2 := by ring
          have e1 : 4 * k + 1 + 5 - 1 = 4 * (k + 1) + 1 := by omega
          have e4 : 4 * k + 1 + 5 - 4 = 4 * k + 2 := by omega
          have e5 : 4 * k + 1 + 5 - 5 = 4 * k + 1 := by omega
          rw [e1, e4, e5, e0, hF2 (k + 1), hF1 (k + 1), hF2 k, hF1 k]
          push_cast
          ring
        · have e0 : 4 * k + 2 + 5 = 4 * (k + 1) + 3 := by ring
          have e1 : 4 * k + 2 + 5 - 1 = 4 * (k + 1) + 2 := by omega
          have e4 : 4 * k + 2 + 5 - 4 = 4 * k + 3 := by omega
          have e5 : 4 * k + 2 + 5 - 5 = 4 * k + 2 := by omega
          rw [e1, e4, e5, e0, hF3 (k + 1), hF2 (k + 1), hF3 k, hF2 k]
          push_cast
          ring
        · have e0 : 4 * k + 3 + 5 = 4 * (k + 2) := by ring
          have e1 : 4 * k + 3 + 5 - 1 = 4 * (k + 1) + 3 := by omega
          have e4 : 4 * k + 3 + 5 - 4 = 4 * (k + 1) := by omega
          have e5 : 4 * k + 3 + 5 - 5 = 4 * k + 3 := by omega
          rw [e1, e4, e5, e0, hF0 (k + 2), hF3 (k + 1), hF0 (k + 1), hF3 k]
          push_cast
          ring
  intro n
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P5235844792767311578.a, A047380,
    A047380.P303040601324258645.a, SequenceMachineLib.memo_apply, hn1]
  exact key n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(1, 2*n)-n/3)` -/
theorem A047206.P3035895561962836918.correct : A047206.P3035895561962836918.Spec := by
  intro n
  have hlor : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hleft : ∀ k : ℕ, P3035895561962836918.a k = (((10 * k + 9) / 6 : ℕ) : ℤ) := by
    intro k
    simp only [P3035895561962836918.a, SequenceMachineLib.memo_apply]
    rw [hlor k]
    unfold SequenceMachineLib.roundAway
    have hnonneg : (0 : ℚ) ≤ ((2 * k + 1 : ℕ) : ℚ) - (k : ℚ) / 3 := by
      push_cast
      linarith
    rw [if_pos hnonneg]
    have heq : ((2 * k + 1 : ℕ) : ℚ) - (k : ℚ) / 3 + 1 / 2 = ((10 * k + 9 : ℕ) : ℚ) / 6 := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    have h1nat : 6 * ((10 * k + 9) / 6) ≤ 10 * k + 9 := by omega
    have h2nat : 10 * k + 9 < 6 * (((10 * k + 9) / 6) + 1) := by omega
    have h1 : (6 : ℚ) * (((10 * k + 9) / 6 : ℕ) : ℚ) ≤ 10 * (k : ℚ) + 9 := by
      exact_mod_cast h1nat
    have h2 : 10 * (k : ℚ) + 9 < (6 : ℚ) * ((((10 * k + 9) / 6 : ℕ) : ℚ) + 1) := by
      exact_mod_cast h2nat
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> linarith
  have hb : ∀ m : ℕ, A047206 (m + 1) = P5264832210253127635.a m := fun m => rfl
  have hkey : ∀ m : ℕ, 4 ≤ m →
      (((10 * m + 9) / 6 : ℕ) : ℤ) =
        (((10 * (m - 1) + 9) / 6 : ℕ) : ℤ) +
        (((10 * (m - 3) + 9) / 6 : ℕ) : ℤ) -
        (((10 * (m - 4) + 9) / 6 : ℕ) : ℤ) := by
    intro m hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
    have e1 : t + 4 - 1 = t + 3 := by omega
    have e2 : t + 4 - 3 = t + 1 := by omega
    have e3 : t + 4 - 4 = t := by omega
    rw [e1, e2, e3]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 6 ∧ t = 6 * q + r :=
      ⟨t / 6, t % 6, by omega, by omega⟩
    interval_cases r <;> omega
  have hmain : ∀ m : ℕ, P5264832210253127635.a m = (((10 * m + 9) / 6 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [P5264832210253127635.a, SequenceMachineLib.rec_of_lt]
      · have h4 : 4 ≤ m := by omega
        have hrec : P5264832210253127635.a m =
            P5264832210253127635.a (m - 1) + P5264832210253127635.a (m - 3) -
              P5264832210253127635.a (m - 4) := by
          have hlen : ([1, 3, 4, 6] : List ℤ).length ≤ m := by simp; omega
          simp only [P5264832210253127635.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega),
            if_pos (show m - 4 < m by omega)]
        rw [hrec, IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega)]
        exact (hkey m h4).symm
  rw [hleft n, hb n, hmain n]

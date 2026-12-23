import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, floor(n/2))+n+1` -/
theorem A047247.P5888117529598874860.correct : A047247.P5888117529598874860.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have h1 : 2 * (k / 2) ≤ k := by omega
    have h2 : k < 2 * (k / 2 + 1) := by omega
    have h1q : ((2 * (k / 2) : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
    have h2q : (k : ℚ) < ((2 * (k / 2 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h1q h2q
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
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
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp [Nat.testBit_zero]
    | succ i =>
        have h0 : (1 : ℕ) / 2 = 0 := rfl
        have h1 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1]
        simp
  have hlor_add2 : ∀ k : ℕ, Nat.lor 1 (k + 2) = Nat.lor 1 k + 2 := by
    intro k
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨m, hm⟩ := he
      have hk : k = 2 * m := by omega
      subst hk
      have h1 : 2 * m + 2 = 2 * (m + 1) := by ring
      rw [h1, hlor_even, hlor_even m]
      ring
    · obtain ⟨m, hm⟩ := ho
      subst hm
      have h1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
      rw [h1, hlor_odd, hlor_odd m]
      ring
  have hlor_int : ∀ k : ℕ, Int.lor 1 (k : ℤ) = ((Nat.lor 1 k : ℕ) : ℤ) := by
    intro k
    first | rfl | simp
  have key : ∀ k : ℕ, ((A047247.P1831666042334594370.a k : ℕ) : ℤ) =
      ((Nat.lor 1 (k / 2) : ℕ) : ℤ) + ((k : ℤ) + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        by_cases hk : k < 4
        · interval_cases k <;> simp [A047247.P1831666042334594370.a,
            SequenceMachineLib.rec_of_lt] <;> decide
        · have hk4 : 4 ≤ k := by omega
          have hlt : k - 4 < k := by omega
          have hle : [2, 3, 4, 5].length ≤ k := by
            simp
            omega
          have hrec : A047247.P1831666042334594370.a k =
              A047247.P1831666042334594370.a (k - 4) + 6 := by
            have h := SequenceMachineLib.rec_of_le [2, 3, 4, 5]
              (fun n a => a (n - 4) + 6) hle
            simp only [A047247.P1831666042334594370.a]
            rw [h]
            simp [hlt]
          have hdiv : k / 2 = (k - 4) / 2 + 2 := by omega
          have hcast : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by
            rw [Nat.cast_sub hk4]
            norm_num
          rw [hrec]
          push_cast
          rw [ih (k - 4) hlt, hdiv, hlor_add2, hcast]
          push_cast
          ring
  have hn1 : n + 1 - 1 = n := by omega
  simp only [A047247.P5888117529598874860.a, A047247,
    SequenceMachineLib.memo_apply, hn1]
  rw [hfloor n, hlor_int (n / 2), key n]

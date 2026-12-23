import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor(n/3)+n%3+2` -/
theorem A047339.P11206977834088399317.correct : A047339.P11206977834088399317.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hle_nat : 3 * (k / 3) ≤ k := by omega
    have hlt_nat : k < 3 * (k / 3) + 3 := by omega
    have hle : (3 : ℚ) * ((k / 3 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle_nat
    have hlt : (k : ℚ) < 3 * ((k / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast hlt_nat
    constructor
    · exact_mod_cast (by linarith : ((k / 3 : ℕ) : ℚ) ≤ (k : ℚ) / 3)
    · exact_mod_cast (by linarith : (k : ℚ) / 3 < ((k / 3 : ℕ) : ℚ) + 1)
  have key : ∀ k : ℕ, P14315633760646662671.a k =
      7 * ((k / 3 : ℕ) : ℤ) + ((k % 3 : ℕ) : ℤ) + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [P14315633760646662671.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        have hstep : P14315633760646662671.a k =
            P14315633760646662671.a (k - 1) + P14315633760646662671.a (k - 3) -
              P14315633760646662671.a (k - 4) := by
          have h := @SequenceMachineLib.rec_of_le ℤ _ ([2, 3, 4, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k (by simpa using hk4)
          simpa [P14315633760646662671.a, show k - 1 < k by omega,
            show k - 3 < k by omega, show k - 4 < k by omega] using h
        rw [hstep, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        omega
  have hA : A047339 (n + 1) = P14315633760646662671.a n := by simp [A047339]
  rw [hA, key n]
  simp only [P11206977834088399317.a, SequenceMachineLib.memo_apply, hfloor n]

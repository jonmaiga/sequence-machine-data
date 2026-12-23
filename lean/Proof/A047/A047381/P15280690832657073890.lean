import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(7/5*n)` -/
theorem A047381.P15280690832657073890.correct : A047381.P15280690832657073890.Spec := by
  intro n
  have key : ∀ n, SequenceMachineLib.rec ([0, 1, 2, 4, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) n =
      ⌊(7 : ℚ) / 5 * (n : ℚ)⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn6 : n < 6
      · interval_cases n <;> rw [SequenceMachineLib.rec_of_lt] <;> simp <;> norm_num
      · have hn6' : 6 ≤ n := by omega
        have hrec := SequenceMachineLib.rec_of_le (α := ℤ) ([0, 1, 2, 4, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
          (show ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ n by show 6 ≤ n; omega)
        rw [hrec]
        dsimp only
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 5 < n by omega),
          if_pos (show n - 6 < n by omega), IH (n - 1) (by omega),
          IH (n - 5) (by omega), IH (n - 6) (by omega)]
        by_cases hn10 : n ≤ 10
        · interval_cases n <;> norm_num
        · have hn11 : 11 ≤ n := by omega
          have hper : ∀ k : ℕ, ⌊(7 : ℚ) / 5 * ((k + 5 : ℕ) : ℚ)⌋ =
              ⌊(7 : ℚ) / 5 * (k : ℚ)⌋ + 7 := by
            intro k
            have heq : (7 : ℚ) / 5 * ((k + 5 : ℕ) : ℚ) =
                (7 : ℚ) / 5 * (k : ℚ) + ((7 : ℤ) : ℚ) := by
              push_cast
              ring
            rw [heq, Int.floor_add_intCast]
          have h1 : ⌊(7 : ℚ) / 5 * (n : ℚ)⌋ =
              ⌊(7 : ℚ) / 5 * ((n - 5 : ℕ) : ℚ)⌋ + 7 := by
            have h := hper (n - 5)
            rwa [Nat.sub_add_cancel (show 5 ≤ n by omega)] at h
          have h2 : ⌊(7 : ℚ) / 5 * ((n - 1 : ℕ) : ℚ)⌋ =
              ⌊(7 : ℚ) / 5 * ((n - 6 : ℕ) : ℚ)⌋ + 7 := by
            have h := hper (n - 6)
            rwa [show n - 6 + 5 = n - 1 by omega] at h
          rw [h1, h2]
          ring
  simp only [P15280690832657073890.a, A047381, A047381.P14519443007112795214.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (key n).symm

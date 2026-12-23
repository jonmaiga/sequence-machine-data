import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `gcd(2, n)+3*n` -/
theorem A047235.P5137216888090538368.correct : A047235.P5137216888090538368.Spec := by
  intro n
  have ha0 : A047235.P5560758299185322021.a 0 = 2 := by
    simp [A047235.P5560758299185322021.a, SequenceMachineLib.rec_of_lt]
  have hrec : ∀ m : ℕ, 1 ≤ m →
      A047235.P5560758299185322021.a m = (6 * (m : ℤ)) - A047235.P5560758299185322021.a (m - 1) := by
    intro m hm
    have hlen : ([(2 : ℤ)] : List ℤ).length ≤ m := by simpa using hm
    have hm1 : m - 1 < m := by omega
    simp [A047235.P5560758299185322021.a, SequenceMachineLib.rec_of_le _ _ hlen, hm1]
  have hgcd : ∀ m : ℕ, Nat.gcd 2 m = if m % 2 = 0 then 2 else 1 := by
    intro m
    have hlt : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hrecgcd : Nat.gcd 2 m = Nat.gcd (m % 2) 2 := Nat.gcd_rec 2 m
    rcases hmod with h | h
    · simp [hrecgcd, h, Nat.gcd_zero_left, Nat.gcd_one_left]
    · simp [hrecgcd, h, Nat.gcd_zero_left, Nat.gcd_one_left]
  have key : ∀ m : ℕ, A047235.P5560758299185322021.a m =
      (Nat.gcd 2 m : ℤ) + 3 * (m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [ha0, Nat.gcd_zero_right]
      · have hm1 : 1 ≤ m := by omega
        have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [hrec m hm1, ih (m - 1) (by omega), hgcd m, hgcd (m - 1), hcast]
        by_cases hpm : m % 2 = 0
        · have hpm1 : ¬ (m - 1) % 2 = 0 := by omega
          rw [if_pos hpm, if_neg hpm1]
          omega
        · have hpm1 : (m - 1) % 2 = 0 := by omega
          rw [if_neg hpm, if_pos hpm1]
          omega
  simp only [P5137216888090538368.a, SequenceMachineLib.memo_apply, A047235, Nat.add_sub_cancel]
  rw [key n]
  omega

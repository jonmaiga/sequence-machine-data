import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=5, a(4)=7` -/
theorem A047392.P1903338813957534948.correct : A047392.P1903338813957534948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [A047392.P1903338813957534948.a, SequenceMachineLib.rec_of_lt, A047392, A047392.P7919398381241261674.a]
    · push_neg at hn
      have hge : ([0, 1, 3, 5, 7] : List ℤ).length ≤ n := hn
      have h1 : n - 1 < n := by omega
      have h4 : n - 4 < n := by omega
      have h5 : n - 5 < n := by omega
      have hrec : A047392.P1903338813957534948.a n =
          A047392.P1903338813957534948.a (n - 1) + A047392.P1903338813957534948.a (n - 4) - A047392.P1903338813957534948.a (n - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hge
        simp only [A047392.P1903338813957534948.a, if_pos h1, if_pos h4, if_pos h5] at h ⊢
        exact h
      have hformula : ∀ m : ℕ, A047392 (m + 1) = (m : ℤ) + ⌊(3 * (m : ℚ)) / 4⌋ := by
        intro m
        simp [A047392, A047392.P7919398381241261674.a]
      have hf1 : ⌊(3 * ((n - 1 : ℕ) : ℚ)) / 4⌋ = ⌊(3 * (n : ℚ)) / 4 - 3 / 4⌋ := by
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        ring
      have hf4 : ⌊(3 * ((n - 4 : ℕ) : ℚ)) / 4⌋ = ⌊(3 * (n : ℚ)) / 4⌋ - 3 := by
        have e : (3 * ((n - 4 : ℕ) : ℚ)) / 4 = (3 * (n : ℚ)) / 4 + ((-3 : ℤ) : ℚ) := by
          rw [Nat.cast_sub (by omega : 4 ≤ n)]
          push_cast
          ring
        rw [e, Int.floor_add_intCast]
        ring
      have hf5 : ⌊(3 * ((n - 5 : ℕ) : ℚ)) / 4⌋ = ⌊(3 * (n : ℚ)) / 4 - 3 / 4⌋ - 3 := by
        have e : (3 * ((n - 5 : ℕ) : ℚ)) / 4 = ((3 * (n : ℚ)) / 4 - 3 / 4) + ((-3 : ℤ) : ℚ) := by
          rw [Nat.cast_sub (by omega : 5 ≤ n)]
          push_cast
          ring
        rw [e, Int.floor_add_intCast]
        ring
      have cz1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have cz4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
      have cz5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
      rw [hrec, ih (n - 1) h1, ih (n - 4) h4, ih (n - 5) h5, hformula n, hformula (n - 1), hformula (n - 4), hformula (n - 5), hf1, hf4, hf5, cz1, cz4, cz5]
      ring

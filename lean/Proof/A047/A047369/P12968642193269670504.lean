import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-5)+7` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=5` -/
theorem A047369.P12968642193269670504.correct : A047369.P12968642193269670504.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 5
    · have ha : P12968642193269670504.a n = n + 1 := by
        have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 4, 5] (fun n a => a (n - 5) + 7) hn
        interval_cases n <;> exact h
      have hfloor : ⌊(n : ℚ) / 5⌋ = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        refine ⟨?_, ?_⟩
        · positivity
        · have h5 : (n : ℚ) < 5 := by exact_mod_cast hn
          linarith
      have hrhs : A047369 (n + 1) = (n : ℤ) + 1 + 2 * ⌊(n : ℚ) / 5⌋ := by
        simp [A047369, A047369.P276909241574497612.a]
      rw [hrhs, hfloor]
      have haZ : (P12968642193269670504.a n : ℤ) = (n : ℤ) + 1 := by
        exact_mod_cast ha
      rw [haZ]
      ring
    · have hn5 : 5 ≤ n := by omega
      have ha : P12968642193269670504.a n = P12968642193269670504.a (n - 5) + 7 := by
        have hlen : [1, 2, 3, 4, 5].length ≤ n := by
          show 5 ≤ n
          omega
        have h := SequenceMachineLib.rec_of_le [1, 2, 3, 4, 5] (fun n a => a (n - 5) + 7) hlen
        have hlt : n - 5 < n := by omega
        simp [hlt] at h
        exact h
      have hcastQ : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
        rw [Nat.cast_sub hn5]
        norm_num
      have hfloor : ⌊(n : ℚ) / 5⌋ = ⌊((n - 5 : ℕ) : ℚ) / 5⌋ + 1 := by
        have hdiv : (n : ℚ) / 5 = ((n - 5 : ℕ) : ℚ) / 5 + 1 := by
          rw [hcastQ]
          ring
        rw [hdiv, Int.floor_add_one]
      have hrhs : A047369 (n + 1) = (n : ℤ) + 1 + 2 * ⌊(n : ℚ) / 5⌋ := by
        simp [A047369, A047369.P276909241574497612.a]
      have ih' := IH (n - 5) (by omega)
      have ih'' : (P12968642193269670504.a (n - 5) : ℤ) =
          ((n - 5 : ℕ) : ℤ) + 1 + 2 * ⌊((n - 5 : ℕ) : ℚ) / 5⌋ := by
        simp only [A047369, A047369.P276909241574497612.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel] at ih'
        exact ih'
      have haZ : (P12968642193269670504.a n : ℤ) =
          (P12968642193269670504.a (n - 5) : ℤ) + 7 := by
        exact_mod_cast ha
      rw [hrhs, haZ, ih'', hfloor]
      have hcastZ : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by
        rw [Nat.cast_sub hn5]
        norm_num
      rw [hcastZ]
      ring

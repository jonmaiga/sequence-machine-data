import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `6+a(n-3)` with `a(0)=1, a(1)=2, a(2)=3` -/
theorem A047245.P15259370319327161121.correct : A047245.P15259370319327161121.Spec := by
  intro n
  have hRHS : ∀ k : ℕ, A047245 (k + 1) = 3 * ⌊(k : ℚ) / 3⌋ + (k + 1 : ℤ) := by
    intro k
    simp [A047245, P17271376881862961864.a]
  rw [hRHS]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · have hfloor0 : ⌊(n : ℚ) / 3⌋ = 0 := by
        rw [Int.floor_eq_iff]
        simp only [Int.cast_zero, zero_add]
        refine ⟨by positivity, ?_⟩
        have hnQ : (n : ℚ) < 3 := by exact_mod_cast hn
        linarith
      rw [hfloor0]
      unfold P15259370319327161121.a
      rw [SequenceMachineLib.rec_of_lt [1, 2, 3] (fun n a => 6 + a (n - 3)) (by simpa using hn)]
      interval_cases n <;> simp <;> norm_num
    · have hn3 : 3 ≤ n := by omega
      have hrec : P15259370319327161121.a n = 6 + P15259370319327161121.a (n - 3) := by
        unfold P15259370319327161121.a
        rw [SequenceMachineLib.rec_of_le [1, 2, 3] (fun n a => 6 + a (n - 3)) (by simpa using hn3)]
        simp [show n - 3 < n by omega]
      have ih' := ih (n - 3) (by omega)
      have hcastQ : (n : ℚ) / 3 = (((n - 3 : ℕ) : ℚ) / 3) + 1 := by
        rw [Nat.cast_sub hn3]
        push_cast
        ring
      have hfloor : ⌊(n : ℚ) / 3⌋ = ⌊(((n - 3 : ℕ) : ℚ) / 3)⌋ + 1 := by
        rw [hcastQ, Int.floor_add_one]
      have hcastInt : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by
        simp [Nat.cast_sub hn3]
      rw [hrec]
      push_cast
      rw [ih', hfloor, hcastInt]
      ring

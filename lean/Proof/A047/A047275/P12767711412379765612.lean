import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*round(n/3)+n` -/
theorem A047275.P12767711412379765612.correct : A047275.P12767711412379765612.Spec := by
  unfold A047275.P12767711412379765612.Spec
  intro n
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℚ) / 3) = (((m + 1) / 3 : ℕ) : ℤ) := by
    intro m
    have hm : m = 3 * (m / 3) + m % 3 := by omega
    have hmQ : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by exact_mod_cast hm
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℚ) ≤ (m : ℚ) / 3 by positivity)]
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    rcases hmod with h | h | h
    · have hdiv : (m + 1) / 3 = m / 3 := by omega
      have hr : ((m % 3 : ℕ) : ℚ) = 0 := by simp [h]
      rw [hdiv]
      rw [hr] at hmQ
      constructor <;> linarith
    · have hdiv : (m + 1) / 3 = m / 3 := by omega
      have hr : ((m % 3 : ℕ) : ℚ) = 1 := by simp [h]
      rw [hdiv]
      rw [hr] at hmQ
      constructor <;> linarith
    · have hdiv : (m + 1) / 3 = m / 3 + 1 := by omega
      have hr : ((m % 3 : ℕ) : ℚ) = 2 := by simp [h]
      rw [hdiv]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hr] at hmQ
      constructor <;> linarith
  simp only [A047275.P12767711412379765612.a, A047275, A047275.P5945346147382635457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [hround] <;> simp [SequenceMachineLib.rec_of_lt]
    · push_neg at hn
      have hlen : ([0, 1, 6, 7] : List ℤ).length ≤ n := by simpa using hn
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      dsimp only
      rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega), ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega), hround n, hround (n - 1), hround (n - 3), hround (n - 4)]
      omega

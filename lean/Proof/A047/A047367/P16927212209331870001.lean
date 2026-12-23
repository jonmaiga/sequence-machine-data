import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047317(n+1)-1` -/
theorem A047367.P16927212209331870001.correct : A047367.P16927212209331870001.Spec := by
  show ∀ n, A047367.P16927212209331870001.a n = A047367 (n + 1)
  intro n
  have key : ∀ k, A047317.P6404990749782166978.a k = ⌊(7 * (k : ℚ) + 1) / 5⌋ + 1 := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k IH
    by_cases hk : k < 6
    · interval_cases k <;> norm_num [A047317.P6404990749782166978.a, SequenceMachineLib.rec_of_lt]
    · push_neg at hk
      have hrec : A047317.P6404990749782166978.a k = A047317.P6404990749782166978.a (k - 1) + A047317.P6404990749782166978.a (k - 5) - A047317.P6404990749782166978.a (k - 6) := by
        have c1 : k - 1 < k := by omega
        have c5 : k - 5 < k := by omega
        have c6 : k - 6 < k := by omega
        have h := SequenceMachineLib.rec_of_le (seeds := [(1 : ℤ), 2, 4, 5, 6, 8]) (step := fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := k) (by simpa using hk)
        simpa [A047317.P6404990749782166978.a, c1, c5, c6] using h
      obtain ⟨m, hm⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      subst hm
      have e1 : m + 6 - 1 = m + 5 := by omega
      have e5 : m + 6 - 5 = m + 1 := by omega
      have e6 : m + 6 - 6 = m := by omega
      rw [e1, e5, e6] at hrec
      rw [hrec, IH (m + 5) (by omega), IH (m + 1) (by omega), IH m (by omega)]
      have hs5 : ⌊(7 * ((m + 5 : ℕ) : ℚ) + 1) / 5⌋ = ⌊(7 * (m : ℚ) + 1) / 5⌋ + 7 := by
        have e : (7 * ((m + 5 : ℕ) : ℚ) + 1) / 5 = (7 * (m : ℚ) + 1) / 5 + ((7 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [e, Int.floor_add_intCast]
      have hs6 : ⌊(7 * ((m + 6 : ℕ) : ℚ) + 1) / 5⌋ = ⌊(7 * ((m + 1 : ℕ) : ℚ) + 1) / 5⌋ + 7 := by
        have e : (7 * ((m + 6 : ℕ) : ℚ) + 1) / 5 = (7 * ((m + 1 : ℕ) : ℚ) + 1) / 5 + ((7 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [e, Int.floor_add_intCast]
      rw [hs5, hs6]
      ring
  have hk := key n
  simp only [A047367.P16927212209331870001.a, SequenceMachineLib.memo_apply, A047317, A047367, A047367.P229363764808022562.a, Nat.add_sub_cancel]
  rw [hk]
  omega

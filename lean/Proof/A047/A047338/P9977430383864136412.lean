import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-4)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4` -/
theorem A047338.P9977430383864136412.correct : A047338.P9977430383864136412.Spec := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n IH
  have hRHS : A047338 (n + 1) = (n + 1 : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    simp [A047338, A047338.P6849355561173755493.a]
  rw [hRHS]
  by_cases hn : n < 4
  · have hfloor0 : ⌊(n : ℚ) / 4⌋ = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero]
        positivity
      · simp only [Int.cast_zero, zero_add]
        have hnq : (n : ℚ) < 4 := by exact_mod_cast hn
        linarith
    rw [hfloor0]
    interval_cases n <;> simp [P9977430383864136412.a, SequenceMachineLib.rec_of_lt] <;> norm_num
  · push_neg at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hlen : ([1, 2, 3, 4] : List ℕ).length ≤ k + 4 := by
      show 4 ≤ k + 4
      omega
    have hrec : P9977430383864136412.a (k + 4) = 7 + P9977430383864136412.a k := by
      have h := SequenceMachineLib.rec_of_le [1, 2, 3, 4] (fun n a => 7 + a (n - 4)) (n := k + 4) hlen
      have hk : k < k + 4 := by omega
      have hsub : k + 4 - 4 = k := by omega
      simpa [P9977430383864136412.a, hk, hsub] using h
    have ihk := IH k (by omega)
    have hRHSk : A047338 (k + 1) = (k + 1 : ℤ) + 3 * ⌊(k : ℚ) / 4⌋ := by
      simp [A047338, A047338.P6849355561173755493.a]
    rw [hRHSk] at ihk
    have hfloor : ⌊((k + 4 : ℕ) : ℚ) / 4⌋ = ⌊(k : ℚ) / 4⌋ + 1 := by
      have he : ((k + 4 : ℕ) : ℚ) / 4 = (k : ℚ) / 4 + 1 := by
        push_cast
        ring
      rw [he]
      simp
    have hcast : (P9977430383864136412.a (k + 4) : ℤ) = 7 + (P9977430383864136412.a k : ℤ) := by
      simp [hrec]
    rw [hcast, ihk, hfloor]
    push_cast
    ring

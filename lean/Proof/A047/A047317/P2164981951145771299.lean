import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((7*(n+1)-1)/5)` -/
theorem A047317.P2164981951145771299.correct : A047317.P2164981951145771299.Spec := by
  intro n
  have hf : ∀ m : ℕ, ⌊((m : ℚ) / 5)⌋ = (((m / 5 : ℕ)) : ℤ) := by
    intro m
    have hnat : m % 5 < 5 := by omega
    have hsum : 5 * (m / 5) + m % 5 = m := by omega
    have hsumQ : (m : ℚ) = 5 * (((m / 5 : ℕ) : ℚ)) + (((m % 5 : ℕ) : ℚ)) := by
      exact_mod_cast hsum.symm
    have hltQ : (((m % 5 : ℕ) : ℚ)) < 5 := by exact_mod_cast hnat
    have hgeQ : (0 : ℚ) ≤ (((m % 5 : ℕ) : ℚ)) := by exact_mod_cast Nat.zero_le _
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · linarith
    · linarith
  have harg : ∀ k : ℕ, ((7 * (k + 1) : ℤ) - 1 : ℚ) / 5 = ((7 * k + 6 : ℕ) : ℚ) / 5 := by
    intro k
    push_cast
    ring
  have keyNat : ∀ k : ℕ, A047317.P6404990749782166978.a k = (((7 * k + 6) / 5 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k (fun k IH => ?_)
    by_cases hk : k < 6
    · have hklt : k < ([1, 2, 4, 5, 6, 8] : List ℤ).length := by simpa using hk
      simp only [A047317.P6404990749782166978.a]
      rw [SequenceMachineLib.rec_of_lt _ _ hklt]
      interval_cases k <;> norm_num
    · have hk6 : 6 ≤ k := by omega
      have hkle : ([1, 2, 4, 5, 6, 8] : List ℤ).length ≤ k := by simpa using hk6
      have hrec : A047317.P6404990749782166978.a k = A047317.P6404990749782166978.a (k - 1) + A047317.P6404990749782166978.a (k - 5) - A047317.P6404990749782166978.a (k - 6) := by
        simp only [A047317.P6404990749782166978.a]
        rw [SequenceMachineLib.rec_of_le _ _ hkle]
        simp [show k - 1 < k by omega, show k - 5 < k by omega, show k - 6 < k by omega]
      rw [hrec, IH (k - 1) (by omega), IH (k - 5) (by omega), IH (k - 6) (by omega)]
      have hnat : (7 * (k - 1) + 6) / 5 + (7 * (k - 5) + 6) / 5 = (7 * k + 6) / 5 + (7 * (k - 6) + 6) / 5 := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
        have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega, show 7 * (m + 5) + 6 = 7 * m + 41 by ring, show 7 * (m + 1) + 6 = 7 * m + 13 by ring, show 7 * (m + 6) + 6 = 7 * m + 48 by ring]
        rcases hm with hm | hm | hm | hm | hm <;> omega
      have hcast : (((7 * (k - 1) + 6) / 5 + (7 * (k - 5) + 6) / 5 : ℕ) : ℤ) = (((7 * k + 6) / 5 + (7 * (k - 6) + 6) / 5 : ℕ) : ℤ) := by exact_mod_cast hnat
      simp only [Nat.cast_add] at hcast
      linarith
  simp only [P2164981951145771299.a, A047317, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [keyNat n, harg n, hf (7 * n + 6)]

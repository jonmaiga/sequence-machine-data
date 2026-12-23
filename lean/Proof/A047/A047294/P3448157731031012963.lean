import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(floor((7*(n+1)-5)/2)/2)` -/
theorem A047294.P3448157731031012963.correct : A047294.P3448157731031012963.Spec := by
  intro n
  have hf : ∀ k : ℕ, P3448157731031012963.a k = (((7 * k + 4) / 4 : ℕ) : ℤ) := by
    intro k
    have hL : P3448157731031012963.a k =
        ⌈(⌊((7 * (k + 1) : ℤ) - 5 : ℚ) / 2⌋ : ℚ) / 2⌉ := rfl
    rw [hL]
    have hf1 := Int.floor_le (((7 * (k + 1) : ℤ) - 5 : ℚ) / 2)
    have hf2 := Int.lt_floor_add_one (((7 * (k + 1) : ℤ) - 5 : ℚ) / 2)
    set A : ℤ := ⌊((7 * (k + 1) : ℤ) - 5 : ℚ) / 2⌋ with hAdef
    push_cast at hf1 hf2
    have hc1 := Int.le_ceil ((A : ℚ) / 2)
    have hc2 := Int.ceil_lt_add_one ((A : ℚ) / 2)
    set C : ℤ := ⌈(A : ℚ) / 2⌉ with hCdef
    have hA1 : 2 * A ≤ 7 * (k : ℤ) + 2 := by
      have hQ : (2 : ℚ) * (A : ℚ) ≤ 7 * (k : ℚ) + 2 := by linarith
      exact_mod_cast hQ
    have hA2 : 7 * (k : ℤ) + 2 < 2 * A + 2 := by
      have hQ : 7 * (k : ℚ) + 2 < (2 : ℚ) * (A : ℚ) + 2 := by linarith
      exact_mod_cast hQ
    have hC1 : A ≤ 2 * C := by
      have hQ : (A : ℚ) ≤ (2 : ℚ) * (C : ℚ) := by linarith
      exact_mod_cast hQ
    have hC2 : 2 * C < A + 2 := by
      have hQ : (2 : ℚ) * (C : ℚ) < (A : ℚ) + 2 := by linarith
      exact_mod_cast hQ
    omega
  have hb : ∀ k : ℕ, P7003508793639367296.a k = (((7 * k + 4) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num [P7003508793639367296.a, SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
        have hlen : [(1 : ℤ), 2, 4, 6, 8].length ≤ m + 5 := by
          have hlen_eq : [(1 : ℤ), 2, 4, 6, 8].length = 5 := rfl
          omega
        have hrec := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 6, 8]
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        have h1 : P7003508793639367296.a (m + 5) =
            P7003508793639367296.a (m + 5 - 1) + P7003508793639367296.a (m + 5 - 4) -
              P7003508793639367296.a (m + 5 - 5) := by
          have hlt1 : m + 5 - 1 < m + 5 := by omega
          have hlt4 : m + 5 - 4 < m + 5 := by omega
          have hlt5 : m + 5 - 5 < m + 5 := by omega
          show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 6, 8]
              (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m + 5) =
            SequenceMachineLib.rec [(1 : ℤ), 2, 4, 6, 8]
                (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m + 5 - 1) +
              SequenceMachineLib.rec [(1 : ℤ), 2, 4, 6, 8]
                (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m + 5 - 4) -
              SequenceMachineLib.rec [(1 : ℤ), 2, 4, 6, 8]
                (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m + 5 - 5)
          rw [hrec]
          simp only [if_pos hlt1, if_pos hlt4, if_pos hlt5]
        rw [h1, ih (m + 5 - 1) (by omega), ih (m + 5 - 4) (by omega), ih (m + 5 - 5) (by omega)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
          show m + 5 - 5 = m by omega]
        have hmmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hmmod with h | h | h | h
        · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q := ⟨m / 4, by omega⟩
          have e1 : (7 * (4 * q + 4) + 4) / 4 = 7 * q + 8 := by omega
          have e2 : (7 * (4 * q + 1) + 4) / 4 = 7 * q + 2 := by omega
          have e3 : (7 * (4 * q) + 4) / 4 = 7 * q + 1 := by omega
          have e4 : (7 * (4 * q + 5) + 4) / 4 = 7 * q + 9 := by omega
          rw [e1, e2, e3, e4]
          push_cast
          ring
        · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
          have e1 : (7 * (4 * q + 1 + 4) + 4) / 4 = 7 * q + 9 := by omega
          have e2 : (7 * (4 * q + 1 + 1) + 4) / 4 = 7 * q + 4 := by omega
          have e3 : (7 * (4 * q + 1) + 4) / 4 = 7 * q + 2 := by omega
          have e4 : (7 * (4 * q + 1 + 5) + 4) / 4 = 7 * q + 11 := by omega
          rw [e1, e2, e3, e4]
          push_cast
          ring
        · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
          have e1 : (7 * (4 * q + 2 + 4) + 4) / 4 = 7 * q + 11 := by omega
          have e2 : (7 * (4 * q + 2 + 1) + 4) / 4 = 7 * q + 6 := by omega
          have e3 : (7 * (4 * q + 2) + 4) / 4 = 7 * q + 4 := by omega
          have e4 : (7 * (4 * q + 2 + 5) + 4) / 4 = 7 * q + 13 := by omega
          rw [e1, e2, e3, e4]
          push_cast
          ring
        · obtain ⟨q, rfl⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
          have e1 : (7 * (4 * q + 3 + 4) + 4) / 4 = 7 * q + 13 := by omega
          have e2 : (7 * (4 * q + 3 + 1) + 4) / 4 = 7 * q + 8 := by omega
          have e3 : (7 * (4 * q + 3) + 4) / 4 = 7 * q + 6 := by omega
          have e4 : (7 * (4 * q + 3 + 5) + 4) / 4 = 7 * q + 15 := by omega
          rw [e1, e2, e3, e4]
          push_cast
          ring
  rw [hf n]
  have hR : A047294 (n + 1) = P7003508793639367296.a n := by
    simp [A047294]
  rw [hR, hb n]

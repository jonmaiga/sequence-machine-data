import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+6` with `a(0)=0, a(1)=1, a(2)=3` -/
theorem A047242.P12856744579472273207.correct : A047242.P12856744579472273207.Spec := by
  have hRHS : ∀ k : ℕ, A047242 (k + 1) =
      (k : ℤ) + ⌊(k : ℚ) / 3⌋ + ⌊((2 * (k + 1) : ℤ) - 2 : ℚ) / 3⌋ := by
    intro k
    simp [A047242, A047242.P3888921886104642664.a]
  have ha0 : P12856744579472273207.a 0 = 0 := by
    simp [P12856744579472273207.a, SequenceMachineLib.rec_of_lt]
  have ha1 : P12856744579472273207.a 1 = 1 := by
    simp [P12856744579472273207.a, SequenceMachineLib.rec_of_lt]
  have ha2 : P12856744579472273207.a 2 = 3 := by
    simp [P12856744579472273207.a, SequenceMachineLib.rec_of_lt]
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    by_cases hn : n < 3
    · interval_cases n
      · norm_num [ha0, A047242, A047242.P3888921886104642664.a]
      · norm_num [ha1, A047242, A047242.P3888921886104642664.a]
      · norm_num [ha2, A047242, A047242.P3888921886104642664.a]
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hrec : P12856744579472273207.a (m + 3) =
          P12856744579472273207.a m + 6 := by
        unfold P12856744579472273207.a
        rw [SequenceMachineLib.rec_of_le _ _
          (by show (3 : ℕ) ≤ m + 3; omega)]
        have hlt : m < m + 3 := by omega
        have hsub : m + 3 - 3 = m := by omega
        simp only [hsub, if_pos hlt]
      have h1 : ⌊(((m + 3 : ℕ) : ℚ) / 3)⌋ = ⌊(m : ℚ) / 3⌋ + 1 := by
        have e : (((m + 3 : ℕ) : ℚ) / 3) = (m : ℚ) / 3 + 1 := by
          push_cast
          ring
        rw [e, Int.floor_add_one]
      have h2 : ⌊((2 * (((m + 3 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 3⌋ =
          ⌊((2 * ((m : ℤ) + 1) : ℤ) - 2 : ℚ) / 3⌋ + 2 := by
        have e : (((2 * (((m + 3 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 3) =
            (((2 * ((m : ℤ) + 1) : ℤ) - 2 : ℚ) / 3) + 1 + 1 := by
          push_cast
          ring
        rw [e, Int.floor_add_one, Int.floor_add_one]
        ring
      have IHm := IH m (by omega)
      rw [hrec]
      push_cast
      rw [IHm, hRHS m, hRHS (m + 3), h1, h2]
      push_cast
      ring

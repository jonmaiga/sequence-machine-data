import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n%3)!]+n` -/
theorem A047282.P4283091026287798079.correct : A047282.P4283091026287798079.Spec := by
  unfold P4283091026287798079.Spec
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 3 * (m / 3) ≤ m := by omega
    have h2 : m < 3 * (m / 3 + 1) := by omega
    have h1q : (3 : ℚ) * ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) := by
      have hh : ((3 * (m / 3) : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      push_cast at hh
      exact hh
    have h2q : (m : ℚ) < 3 * (((m / 3 : ℕ) : ℚ) + 1) := by
      have hh : (m : ℚ) < ((3 * (m / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at hh
      exact hh
    constructor
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
  have hfloor' : ∀ k : ℕ, ⌊((k : ℚ) + 1) / 3⌋ = (((k + 1) / 3 : ℕ) : ℤ) := by
    intro k
    have hk : ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hk]
    exact hfloor (k + 1)
  induction n with
  | zero =>
    norm_num [P4283091026287798079.a, P4283091026287798079.f1, A047282, A047282.P12566216436458773350.a, SequenceMachineLib.memo_apply, hfloor', Finset.sum_range_succ]
  | succ k ih =>
    have hcases : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
    simp only [Nat.succ_eq_add_one, P4283091026287798079.a, P4283091026287798079.f1, A047282, A047282.P12566216436458773350.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, Finset.sum_range_succ, hfloor'] at ih ⊢
    push_cast at ih ⊢
    rcases hcases with hc | hc | hc
    · have hf : Nat.factorial ((k + 1) % 3) = 1 := by rw [hc]; norm_num [Nat.factorial]
      rw [hf] at ⊢
      omega
    · have hf : Nat.factorial ((k + 1) % 3) = 1 := by rw [hc]; norm_num [Nat.factorial]
      rw [hf] at ⊢
      omega
    · have hf : Nat.factorial ((k + 1) % 3) = 2 := by rw [hc]; norm_num [Nat.factorial]
      rw [hf] at ⊢
      omega

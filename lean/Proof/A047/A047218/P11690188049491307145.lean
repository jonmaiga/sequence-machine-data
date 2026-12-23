import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(∑{#}[2, n/#!])` -/
theorem A047218.P11690188049491307145.correct : A047218.P11690188049491307145.Spec := by
  unfold P11690188049491307145.Spec
  intro n
  have ha : P11690188049491307145.a n = ⌈5 * (n : ℚ) / 2⌉ := by
    simp only [P11690188049491307145.a, P11690188049491307145.f1, SequenceMachineLib.memo_apply]
    congr 1
    norm_num [Finset.sum_range_succ] <;> ring
  have hb : A047218 (n + 1) = ⌊5 * ((n : ℚ) + 1) / 2⌋ - 2 := by
    simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [ha, hb]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have hceil : ⌈5 * (((2 * k : ℕ) : ℚ)) / 2⌉ = 5 * (k : ℤ) := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊5 * ((((2 * k : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (k : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hceil, hfloor]
    ring
  · subst hk
    have hceil : ⌈5 * (((2 * k + 1 : ℕ) : ℚ)) / 2⌉ = 5 * (k : ℤ) + 3 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊5 * ((((2 * k + 1 : ℕ) : ℚ) + 1)) / 2⌋ = 5 * (k : ℤ) + 5 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hceil, hfloor]
    ring

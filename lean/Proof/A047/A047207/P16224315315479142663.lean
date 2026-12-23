import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((5*(n+1)-3)/4)` -/
theorem A047207.P16224315315479142663.correct : A047207.P16224315315479142663.Spec := by
  have hfloor : ∀ k : ℕ, ⌊((5 * (k + 1) : ℤ) - 3 : ℚ) / 4⌋ =
      (k : ℤ) + (((k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    have h1 : 4 * ((k + 2) / 4) ≤ k + 2 := by omega
    have h2 : k + 2 < 4 * ((k + 2) / 4) + 4 := by omega
    have h1q : (4 : ℚ) * (((k + 2) / 4 : ℕ) : ℚ) ≤ (k : ℚ) + 2 := by
      exact_mod_cast h1
    have h2q : (k : ℚ) + 2 < (4 : ℚ) * (((k + 2) / 4 : ℕ) : ℚ) + 4 := by
      exact_mod_cast h2
    have heq : (((5 * (k + 1) : ℤ) - 3 : ℚ) / 4) = (5 * (k : ℚ) + 2) / 4 := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_natCast]
    constructor <;> linarith
  have key : ∀ n : ℕ, A047207.P5182596554560112218.a n =
      ⌊((5 * (n + 1) : ℤ) - 3 : ℚ) / 4⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
          simp [A047207.P5182596554560112218.a, SequenceMachineLib.rec_of_lt] <;>
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ m + 5 := by
          show 5 ≤ m + 5
          omega
        have hb : A047207.P5182596554560112218.a (m + 5) =
            A047207.P5182596554560112218.a (m + 4) +
              A047207.P5182596554560112218.a (m + 1) -
              A047207.P5182596554560112218.a m := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
          have e1 : m + 5 - 1 = m + 4 := by omega
          have e4 : m + 5 - 4 = m + 1 := by omega
          have e5 : m + 5 - 5 = m := by omega
          have l1 : m + 4 < m + 5 := by omega
          have l4 : m + 1 < m + 5 := by omega
          have l5 : m < m + 5 := by omega
          simpa [A047207.P5182596554560112218.a, e1, e4, e5, l1, l4, l5] using h
        have hdiv : ((m + 5 + 2) / 4 : ℕ) + ((m + 2) / 4 : ℕ) =
            ((m + 4 + 2) / 4 : ℕ) + ((m + 1 + 2) / 4 : ℕ) := by omega
        have hdivz : (((m + 5 + 2) / 4 : ℕ) : ℤ) + (((m + 2) / 4 : ℕ) : ℤ) =
            (((m + 4 + 2) / 4 : ℕ) : ℤ) + (((m + 1 + 2) / 4 : ℕ) : ℤ) := by
          exact_mod_cast hdiv
        rw [hb, IH (m + 4) (by omega), IH (m + 1) (by omega), IH m (by omega),
          hfloor (m + 5), hfloor (m + 4), hfloor (m + 1), hfloor m]
        push_cast
        push_cast at hdivz
        linarith
  intro n
  simp only [P16224315315479142663.a, SequenceMachineLib.memo_apply, A047207,
    Nat.add_sub_cancel]
  rw [key n]

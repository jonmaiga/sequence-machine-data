import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=4, a(4)=8` -/
theorem A047338.P5902389382644055676.correct : A047338.P5902389382644055676.Spec := by
  unfold A047338.P5902389382644055676.Spec
  intro n
  have hf : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have h1 : k / 4 * 4 ≤ k := by omega
    have h2 : k < (k / 4 + 1) * 4 := by omega
    have h1Q : ((k / 4 : ℕ) : ℚ) * 4 ≤ (k : ℚ) := by exact_mod_cast h1
    have h2Q : (k : ℚ) < (((k / 4 : ℕ) : ℚ) + 1) * 4 := by exact_mod_cast h2
    constructor
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
  have key : ∀ m, A047338.P5902389382644055676.a m = (m : ℤ) + 1 + 3 * ((m / 4 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [A047338.P5902389382644055676.a, SequenceMachineLib.rec_of_lt]
      · have hm5 : 5 ≤ m := by omega
        have hrec : A047338.P5902389382644055676.a m =
            A047338.P5902389382644055676.a (m - 1) + A047338.P5902389382644055676.a (m - 4) -
              A047338.P5902389382644055676.a (m - 5) := by
          unfold A047338.P5902389382644055676.a
          rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm5)]
          dsimp only
          rw [if_pos (show m - 1 < m by omega), if_pos (show m - 4 < m by omega),
            if_pos (show m - 5 < m by omega)]
        rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
        omega
  rw [key n]
  unfold A047338 A047338.P6849355561173755493.a
  simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hf n]

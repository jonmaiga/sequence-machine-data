import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A130766(n)-1+n` -/
theorem A047351.P6799353010843346186.correct : A047351.P6799353010843346186.Spec := by
  unfold P6799353010843346186.Spec
  intro n
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast Nat.div_mul_le_self m 4
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 4)]
      exact_mod_cast (show m < (m / 4 + 1) * 4 by omega)
  have hfloor1 : ∀ m : ℕ, ⌊((m : ℚ) + 1) / 4⌋ = (((m + 1) / 4 : ℕ) : ℤ) := by
    intro m
    have he : ((m : ℚ) + 1) = (((m + 1 : ℕ) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [he, hfloor]
  have hc0 : A047351.P4089173670636868111.a 0 = 0 := by
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 2, 4, 7] _ 0 (by decide)]; decide
  have hc1 : A047351.P4089173670636868111.a 1 = 1 := by
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 2, 4, 7] _ 1 (by decide)]; decide
  have hc2 : A047351.P4089173670636868111.a 2 = 2 := by
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 2, 4, 7] _ 2 (by decide)]; decide
  have hc3 : A047351.P4089173670636868111.a 3 = 4 := by
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 2, 4, 7] _ 3 (by decide)]; decide
  have hc4 : A047351.P4089173670636868111.a 4 = 7 := by
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_lt ℤ _ [0, 1, 2, 4, 7] _ 4 (by decide)]; decide
  have hrecB : ∀ n, 5 ≤ n → A047351.P4089173670636868111.a n = A047351.P4089173670636868111.a (n - 1) + A047351.P4089173670636868111.a (n - 4) - A047351.P4089173670636868111.a (n - 5) := by
    intro n hn
    unfold A047351.P4089173670636868111.a
    rw [@SequenceMachineLib.rec_of_le ℤ _ [0, 1, 2, 4, 7] _ n hn]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega), if_pos (show n - 5 < n by omega)]
  have key : ∀ n, A047351.P4089173670636868111.a n = 2 * ((n / 4 : ℕ) : ℤ) + (((n + 1) / 4 : ℕ) : ℤ) + (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp only [hc0, hc1, hc2, hc3, hc4] <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have h1 := ih (n - 1) (by omega)
        have h4 := ih (n - 4) (by omega)
        have h5 := ih (n - 5) (by omega)
        have hB := hrecB n hn5
        omega
  have hk := key n
  simp only [P6799353010843346186.a, SequenceMachineLib.memo_apply, A130766, A130766.P3882996922540795249.a, A047351, Nat.add_sub_cancel]
  simp only [hfloor, hfloor1]
  omega

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*floor(n/3)+3+n` -/
theorem A047364.P15662894178626574254.correct : A047364.P15662894178626574254.Spec := by
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hmod : ((m % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt m (show 0 < 3 by omega)
    have hmod0 : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.zero_le (m % 3)
    have hnat : m = 3 * (m / 3) + m % 3 := by omega
    have hdivmod : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hcast : (((m / 3 : ℕ) : ℤ) : ℚ) = ((m / 3 : ℕ) : ℚ) := by norm_cast
    rw [Int.floor_eq_iff, hcast]
    constructor <;> linarith
  have key : ∀ n, A047364.P6091633767157942556.a n = 4 * ⌊(n : ℚ) / 3⌋ + 3 + (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · clear ih
        simp only [hfloor]
        interval_cases n
        · have hr0 := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
          have hr : A047364.P6091633767157942556.a 0 = 3 := by
            have hr1 : SequenceMachineLib.rec (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 3 := by
              simpa using hr0
            exact hr1
          rw [hr]
          norm_num
        · have hr0 := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
          have hr : A047364.P6091633767157942556.a 1 = 4 := by
            have hr1 : SequenceMachineLib.rec (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4 := by
              simpa using hr0
            exact hr1
          rw [hr]
          norm_num
        · have hr0 := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
          have hr : A047364.P6091633767157942556.a 2 = 5 := by
            have hr1 : SequenceMachineLib.rec (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5 := by
              simpa using hr0
            exact hr1
          rw [hr]
          norm_num
        · have hr0 := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
          have hr : A047364.P6091633767157942556.a 3 = 10 := by
            have hr1 : SequenceMachineLib.rec (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 10 := by
              simpa using hr0
            exact hr1
          rw [hr]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        have hrec : A047364.P6091633767157942556.a n = A047364.P6091633767157942556.a (n - 1) + A047364.P6091633767157942556.a (n - 3) - A047364.P6091633767157942556.a (n - 4) := by
          have hr := SequenceMachineLib.rec_of_le (α := ℤ) [3, 4, 5, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn4)
          dsimp only at hr
          rw [if_pos (show n - 1 < n by omega)] at hr
          rw [if_pos (show n - 3 < n by omega)] at hr
          rw [if_pos (show n - 4 < n by omega)] at hr
          exact hr
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        simp only [hfloor]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h <;> omega
  intro n
  simp only [P15662894178626574254.a, A047364, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (key n).symm

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-5)+7` with `a(0)=0, a(1)=3, a(2)=4, a(3)=5, a(4)=6` -/
theorem A047308.P9489892217266006180.correct : A047308.P9489892217266006180.Spec := by
  intro n
  have hR : ∀ m : ℕ, A047308 (m + 1) = 2 * ⌈(m : ℚ) / 5⌉ + (m : ℤ) := by
    intro m
    simp [A047308, A047308.P17500574212671478449.a]
  rw [hR n]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [P9489892217266006180.a, SequenceMachineLib.rec_of_lt]
    · have hn5 : 5 ≤ n := by omega
      have hlt : n - 5 < n := by omega
      have ha : P9489892217266006180.a n = P9489892217266006180.a (n - 5) + 7 := by
        have hrec := SequenceMachineLib.rec_of_le [0, 3, 4, 5, 6] (fun n a => a (n - 5) + 7) (n := n) (by show 5 ≤ n; omega)
        simpa [P9489892217266006180.a, hlt] using hrec
      have ih' := ih (n - 5) hlt
      have hcastQ : (((n - 5 : ℕ) : ℚ)) = (n : ℚ) - 5 := by rw [Nat.cast_sub hn5]; norm_num
      have hcastZ : (((n - 5 : ℕ) : ℤ)) = (n : ℤ) - 5 := by rw [Nat.cast_sub hn5]; norm_num
      have hceil : ⌈(((n - 5 : ℕ) : ℚ) / 5)⌉ = ⌈(n : ℚ) / 5⌉ - 1 := by
        rw [hcastQ]
        have heq : ((n : ℚ) - 5) / 5 = (n : ℚ) / 5 - 1 := by ring
        rw [heq]
        apply le_antisymm
        · rw [Int.ceil_le]
          push_cast
          have h := Int.le_ceil ((n : ℚ) / 5)
          linarith
        · have h : ⌈(n : ℚ) / 5⌉ ≤ ⌈(n : ℚ) / 5 - 1⌉ + 1 := by
            rw [Int.ceil_le]
            push_cast
            have h2 := Int.le_ceil ((n : ℚ) / 5 - 1)
            linarith
          omega
      have haZ : (P9489892217266006180.a n : ℤ) = (P9489892217266006180.a (n - 5) : ℤ) + 7 := by rw [ha]; push_cast; ring
      rw [haZ, ih', hceil, hcastZ]; ring

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7+a(n-2)` with `a(0)=0, a(1)=4` -/
theorem A047345.P236470625113967081.correct : A047345.P236470625113967081.Spec := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  show ((P236470625113967081.a n : ℤ)) = ⌈(7 * (n : ℚ)) / 2⌉
  by_cases hn : n < 2
  · interval_cases n
    · have h := SequenceMachineLib.rec_of_lt [0, 4] (fun n a => 7 + a (n - 2)) (show (0 : ℕ) < [0, 4].length by simp)
      have h0 : P236470625113967081.a 0 = 0 := by
        simpa [P236470625113967081.a] using h
      rw [h0]
      norm_num
    · have h := SequenceMachineLib.rec_of_lt [0, 4] (fun n a => 7 + a (n - 2)) (show (1 : ℕ) < [0, 4].length by simp)
      have h1 : P236470625113967081.a 1 = 4 := by
        simpa [P236470625113967081.a] using h
      rw [h1]
      norm_num
  · have hn2 : 2 ≤ n := by omega
    have hlt : n - 2 < n := by omega
    have hstep : P236470625113967081.a n = 7 + P236470625113967081.a (n - 2) := by
      have h := SequenceMachineLib.rec_of_le [0, 4] (fun n a => 7 + a (n - 2)) (n := n) hn2
      simp [hlt] at h
      exact h
    have ih' : ((P236470625113967081.a (n - 2) : ℤ)) = ⌈(7 * ((n - 2 : ℕ) : ℚ)) / 2⌉ := ih (n - 2) hlt
    rw [hstep]
    push_cast
    rw [ih']
    set X : ℚ := (7 * ((n - 2 : ℕ) : ℚ)) / 2 with hX
    have heq : (7 * (n : ℚ)) / 2 = X + 7 := by
      rw [hX, Nat.cast_sub hn2]
      push_cast
      ring
    rw [heq]
    symm
    rw [Int.ceil_eq_iff]
    constructor
    · have h1 : ((⌈X⌉ : ℤ) : ℚ) < X + 1 := Int.ceil_lt_add_one X
      push_cast
      linarith
    · have h2 : X ≤ ((⌈X⌉ : ℤ) : ℚ) := Int.le_ceil X
      push_cast
      linarith

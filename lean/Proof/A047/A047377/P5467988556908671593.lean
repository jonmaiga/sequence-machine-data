import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-4)+7` with `a(0)=0, a(1)=1, a(2)=4, a(3)=5` -/
theorem A047377.P5467988556908671593.correct : A047377.P5467988556908671593.Spec := by
  intro n
  have hformula : ∀ k : ℕ, A047377 (k + 1) =
      ((k : ℤ) + 1) + ⌊(k : ℚ) / 2⌋ + ⌊((k : ℚ) - 2) / 4⌋ := by
    intro k
    simp [A047377, A047377.P13747638712742402340.a]
  have h0 : P5467988556908671593.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 7) (by decide)
  have h1 : P5467988556908671593.a 1 = 1 :=
    SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 7) (by decide)
  have h2 : P5467988556908671593.a 2 = 4 :=
    SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 7) (by decide)
  have h3 : P5467988556908671593.a 3 = 5 :=
    SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 7) (by decide)
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 4
    · interval_cases n
      · rw [hformula, h0]
        have f1 : ⌊((0 : ℕ) : ℚ) / 2⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        have f2 : ⌊(((0 : ℕ) : ℚ) - 2) / 4⌋ = -1 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        rw [f1, f2]
        norm_num
      · rw [hformula, h1]
        have f1 : ⌊((1 : ℕ) : ℚ) / 2⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        have f2 : ⌊(((1 : ℕ) : ℚ) - 2) / 4⌋ = -1 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        rw [f1, f2]
        norm_num
      · rw [hformula, h2]
        have f1 : ⌊((2 : ℕ) : ℚ) / 2⌋ = 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        have f2 : ⌊(((2 : ℕ) : ℚ) - 2) / 4⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        rw [f1, f2]
        norm_num
      · rw [hformula, h3]
        have f1 : ⌊((3 : ℕ) : ℚ) / 2⌋ = 1 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        have f2 : ⌊(((3 : ℕ) : ℚ) - 2) / 4⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor <;> norm_num
        rw [f1, f2]
        norm_num
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ih := IH m (by omega)
      rw [hformula] at ih
      have hle : [0, 1, 4, 5].length ≤ m + 4 := by
        show 4 ≤ m + 4
        omega
      have hstep : P5467988556908671593.a (m + 4) =
          P5467988556908671593.a m + 7 := by
        show SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 7) (m + 4) =
          SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 7) m + 7
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp [show m + 4 - 4 = m by omega, show m < m + 4 by omega]
      rw [hformula, hstep]
      push_cast
      rw [ih]
      push_cast
      have hr1 : ((m : ℚ) + 4) / 2 = (m : ℚ) / 2 + 1 + 1 := by ring
      have hr2 : ((m : ℚ) + 4 - 2) / 4 = ((m : ℚ) - 2) / 4 + 1 := by ring
      rw [hr1, hr2]
      simp only [Int.floor_add_one]
      omega

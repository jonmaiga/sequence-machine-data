import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(1-A047364(n+1))` -/
theorem A047339.P1156015469659331713.correct : A047339.P1156015469659331713.Spec := by
  intro n
  have hA0 : A047364.P6091633767157942556.a 0 = 3 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 3
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hA1 : A047364.P6091633767157942556.a 1 = 4 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hA2 : A047364.P6091633767157942556.a 2 = 5 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hA3 : A047364.P6091633767157942556.a 3 = 10 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 10
    rw [SequenceMachineLib.rec_of_lt ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hB0 : A047339.P14315633760646662671.a 0 = 2 := by
    show SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 2
    rw [SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hB1 : A047339.P14315633760646662671.a 1 = 3 := by
    show SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 3
    rw [SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hB2 : A047339.P14315633760646662671.a 2 = 4 := by
    show SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 4
    rw [SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have hB3 : A047339.P14315633760646662671.a 3 = 9 := by
    show SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 9
    rw [SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> decide
  have key : ∀ m : ℕ, A047364.P6091633767157942556.a m = A047339.P14315633760646662671.a m + 1 ∧ 1 ≤ A047364.P6091633767157942556.a m ∧ (m = 0 ∨ A047364.P6091633767157942556.a (m - 1) ≤ A047364.P6091633767157942556.a m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
      · have hm4 : 4 ≤ m := by omega
        have hA : A047364.P6091633767157942556.a m = A047364.P6091633767157942556.a (m - 1) + A047364.P6091633767157942556.a (m - 3) - A047364.P6091633767157942556.a (m - 4) := by
          show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m = SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) + SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) - SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4)
          rw [SequenceMachineLib.rec_of_le ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by show 4 ≤ m; omega)] <;> simp only [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega), if_pos (show m - 4 < m by omega)]
        have hB : A047339.P14315633760646662671.a m = A047339.P14315633760646662671.a (m - 1) + A047339.P14315633760646662671.a (m - 3) - A047339.P14315633760646662671.a (m - 4) := by
          show SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m = SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) + SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) - SequenceMachineLib.rec ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4)
          rw [SequenceMachineLib.rec_of_le ([2, 3, 4, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by show 4 ≤ m; omega)] <;> simp only [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega), if_pos (show m - 4 < m by omega)]
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih1a := ih1.1
        have ih3a := ih3.1
        have ih4a := ih4.1
        have hpos1 := ih1.2.1
        have hmono3 : A047364.P6091633767157942556.a (m - 4) ≤ A047364.P6091633767157942556.a (m - 3) := by
          rcases ih3.2.2 with h0 | hle
          · exfalso
            omega
          · have heq : m - 3 - 1 = m - 4 := by omega
            rw [heq] at hle
            exact hle
        refine ⟨?_, ?_, ?_⟩
        · rw [hA, hB]
          linarith
        · rw [hA]
          linarith
        · exact Or.inr (by rw [hA]; linarith)
  show |1 - A047364.P6091633767157942556.a n| = A047339.P14315633760646662671.a n
  have hb1 := (key n).1
  have hbpos := (key n).2.1
  have hnonpos : (1 : ℤ) - A047364.P6091633767157942556.a n ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos]
  linarith

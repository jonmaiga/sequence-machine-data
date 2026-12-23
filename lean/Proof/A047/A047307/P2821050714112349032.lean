import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047362(n+1)+1` -/
theorem A047307.P2821050714112349032.correct : A047307.P2821050714112349032.Spec := by
  unfold P2821050714112349032.Spec
  intro n
  have hfloor : ∀ j : ℕ, ⌊(j : ℚ) / 4⌋ = ((j / 4 : ℕ) : ℤ) := by
    intro j
    rw [Int.floor_eq_iff]
    have hj_eq : (j : ℚ) = ((j % 4 : ℕ) : ℚ) + 4 * ((j / 4 : ℕ) : ℚ) := by
      have h := (Nat.mod_add_div j 4).symm
      exact_mod_cast h
    have hr0 : (0 : ℚ) ≤ ((j % 4 : ℕ) : ℚ) := by positivity
    have hr4 : ((j % 4 : ℕ) : ℚ) < 4 := by
      have h := Nat.mod_lt j (by norm_num : 0 < 4)
      exact_mod_cast h
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hrec : ∀ j : ℕ, A047307.P8705197779479072649.a j =
      (j : ℤ) + 3 + 3 * ((j / 4 : ℕ) : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 5
      · interval_cases j <;>
          simp [A047307.P8705197779479072649.a, SequenceMachineLib.rec_of_lt]
      · have hj5 : 5 ≤ j := by omega
        have hstep : A047307.P8705197779479072649.a j =
            A047307.P8705197779479072649.a (j - 1) + A047307.P8705197779479072649.a (j - 4) -
              A047307.P8705197779479072649.a (j - 5) := by
          have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 6, 10] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := j) (by omega)
          simp only [A047307.P8705197779479072649.a]
          rw [h]
          simp [show j - 1 < j by omega, show j - 4 < j by omega, show j - 5 < j by omega]
        rw [hstep, ih (j - 1) (by omega), ih (j - 4) (by omega), ih (j - 5) (by omega)]
        have h1 : j / 4 = (j - 4) / 4 + 1 := by omega
        have h2 : (j - 1) / 4 = (j - 5) / 4 + 1 := by omega
        rw [h1, h2]
        have c1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        have c4 : ((j - 4 : ℕ) : ℤ) = (j : ℤ) - 4 := by omega
        have c5 : ((j - 5 : ℕ) : ℤ) = (j : ℤ) - 5 := by omega
        rw [c1, c4, c5]
        push_cast
        ring
  have hn : n + 1 - 1 = n := by omega
  have hl : P2821050714112349032.a n = (n : ℤ) + 3 + 3 * ((n / 4 : ℕ) : ℤ) := by
    simp only [P2821050714112349032.a, SequenceMachineLib.memo_apply,
      A047362, A047362.P986576239208204357.a, hn]
    rw [hfloor n]
    ring
  have hr : A047307 (n + 1) = (n : ℤ) + 3 + 3 * ((n / 4 : ℕ) : ℤ) := by
    simp only [A047307, hn]
    exact hrec n
  rw [hl, hr]

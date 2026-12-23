import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(1-n)²%3+2*n` -/
theorem A047268.P9263758432569463478.correct : A047268.P9263758432569463478.Spec := by
  intro n
  have ht : ∀ m : ℕ, Int.tmod ((1 - (m : ℤ)) ^ 2) 3 = if m % 3 = 1 then 0 else 1 := by
    intro m
    have hnn : 0 ≤ (1 - (m : ℤ)) ^ 2 := by positivity
    rw [Int.tmod_eq_emod_of_nonneg hnn]
    have hmod : (m : ℤ) ≡ (↑(m % 3) : ℤ) [ZMOD 3] := by
      unfold Int.ModEq
      omega
    have h1 : (1 - (m : ℤ)) ≡ (1 - (↑(m % 3) : ℤ)) [ZMOD 3] :=
      Int.ModEq.sub (Int.ModEq.refl 1) hmod
    have h2 : ((1 - (m : ℤ)) ^ 2) % 3 = ((1 - (↑(m % 3) : ℤ)) ^ 2) % 3 := h1.pow 2
    have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
      have hlt := Nat.mod_lt m (by norm_num : 0 < 3)
      omega
    rcases hcases with hc | hc | hc <;> rw [h2, hc] <;> norm_num
  have key : ∀ n : ℕ, SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      Int.tmod ((1 - (n : ℤ)) ^ 2) 3 + 2 * (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [SequenceMachineLib.rec_of_lt] <;> norm_num <;> decide
      · have hn4 : 4 ≤ n := by omega
        have hrec_eq : SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
            SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
            SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
            SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := by
          rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn4)]
          simp [show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega]
        rw [hrec_eq, IH (n - 1) (by omega), IH (n - 3) (by omega),
          IH (n - 4) (by omega), ht n, ht (n - 1), ht (n - 3), ht (n - 4)]
        split_ifs <;> omega
  show Int.tmod ((1 - (n : ℤ)) ^ 2) 3 + 2 * (n : ℤ) =
    SequenceMachineLib.rec ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n
  exact (key n).symm

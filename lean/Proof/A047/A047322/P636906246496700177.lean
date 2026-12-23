import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*round(n/4)+n` -/
theorem A047322.P636906246496700177.correct : A047322.P636906246496700177.Spec := by
  unfold A047322.P636906246496700177.Spec
  intro n
  have hround : ∀ k : ℕ, SequenceMachineLib.roundAway ((k : ℚ) / 4) = (((k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    have h1 : (k + 2) / 4 * 4 ≤ k + 2 := by omega
    have h2 : k + 2 < ((k + 2) / 4 + 1) * 4 := by omega
    have h1q : ((((k + 2) / 4 : ℕ) : ℤ) : ℚ) * 4 ≤ (k : ℚ) + 2 := by exact_mod_cast h1
    have h2q : (k : ℚ) + 2 < (((((k + 2) / 4 : ℕ) : ℤ) : ℚ) + 1) * 4 := by exact_mod_cast h2
    constructor <;> linarith
  have key : ∀ k : ℕ, A047322.P466462821680906753.a k = (k : ℤ) + 3 * (((k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num [A047322.P466462821680906753.a, SequenceMachineLib.rec_of_lt]
      · have hk5 : 5 ≤ k := by omega
        have hstep : A047322.P466462821680906753.a k =
            A047322.P466462821680906753.a (k - 1) + A047322.P466462821680906753.a (k - 4) -
            A047322.P466462821680906753.a (k - 5) := by
          unfold A047322.P466462821680906753.a
          rw [SequenceMachineLib.rec_of_le ([0, 1, 5, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simpa using hk5)]
          dsimp only
          rw [if_pos (by omega : k - 1 < k), if_pos (by omega : k - 4 < k), if_pos (by omega : k - 5 < k)]
        rw [hstep, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
        have e1 : k - 1 + 2 = k + 1 := by omega
        have e2 : k - 4 + 2 = k - 2 := by omega
        have e3 : k - 5 + 2 = k - 3 := by omega
        rw [e1, e2, e3]
        have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have c2 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
        have c3 : ((k - 5 : ℕ) : ℤ) = (k : ℤ) - 5 := by omega
        rw [c1, c2, c3]
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm <;> omega
  simp only [A047322.P636906246496700177.a, SequenceMachineLib.memo_apply, hround]
  unfold A047322
  simp only [Nat.add_sub_cancel]
  rw [key n]
  ring

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*floor(n/2)+2*(n+1)-1` -/
theorem A047241.P18333246742079982379.correct : A047241.P18333246742079982379.Spec := by
  intro n
  have key : ∀ m, A047241.P5476610723129142598.a m =
      2 * ⌊(m : ℚ) / 2⌋ + (2 * (m + 1) : ℤ) - 1 := by
    intro m
    induction m with
    | zero =>
        have h0 : A047241.P5476610723129142598.a 0 = 1 := by
          simpa [A047241.P5476610723129142598.a] using
            SequenceMachineLib.rec_of_lt [1]
              (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
              (show (0 : ℕ) < [1].length by simp)
        rw [h0]
        simp
    | succ n ih =>
        have hrec : A047241.P5476610723129142598.a (n + 1) =
            6 * ((n : ℤ) + 1 + 1) - A047241.P5476610723129142598.a n - 8 := by
          have h := SequenceMachineLib.rec_of_le [1]
            (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
            (show [1].length ≤ n + 1 by simp)
          simp only [A047241.P5476610723129142598.a]
          rw [h]
          simp <;> push_cast <;> ring
        rw [hrec, ih]
        have hfloor : ⌊((n + 1 : ℕ) : ℚ) / 2⌋ + ⌊(n : ℚ) / 2⌋ = (n : ℤ) := by
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
          · subst hk
            have e1 : ⌊(((k + k : ℕ)) : ℚ) / 2⌋ = (k : ℤ) := by
              have hr : (((k + k : ℕ)) : ℚ) / 2 = (k : ℚ) := by
                push_cast
                ring
              rw [hr]
              simp
            have e2 : ⌊(((k + k + 1 : ℕ)) : ℚ) / 2⌋ = (k : ℤ) := by
              have hr : (((k + k + 1 : ℕ)) : ℚ) / 2 = (k : ℚ) + 1 / 2 := by
                push_cast
                ring
              rw [hr, Int.floor_eq_iff]
              constructor <;> push_cast <;> linarith
            rw [e1, e2]
            push_cast <;> ring
          · subst hk
            have e1 : ⌊(((2 * k + 1 : ℕ)) : ℚ) / 2⌋ = (k : ℤ) := by
              have hr : (((2 * k + 1 : ℕ)) : ℚ) / 2 = (k : ℚ) + 1 / 2 := by
                push_cast
                ring
              rw [hr, Int.floor_eq_iff]
              constructor <;> push_cast <;> linarith
            have e2 : ⌊(((2 * k + 1 + 1 : ℕ)) : ℚ) / 2⌋ = (k : ℤ) + 1 := by
              have hr : (((2 * k + 1 + 1 : ℕ)) : ℚ) / 2 = (k : ℚ) + 1 := by
                push_cast
                ring
              rw [hr, Int.floor_eq_iff]
              constructor <;> push_cast <;> linarith
            rw [e1, e2]
            push_cast <;> ring
        push_cast
        push_cast at hfloor
        omega
  simp only [P18333246742079982379.a, A047241, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact (key n).symm

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `4*(n+1)-3-2*floor((n+1)/3)-3*floor((n+2)/3)` -/
theorem A047350.P1352177188727989440.correct : A047350.P1352177188727989440.Spec := by
  intro n
  have key : ∀ k, ((P10128043703620444739.a k : ℤ)) =
      (4 * (k + 1) : ℤ) - 3 - 2 * ⌊(k + 1 : ℚ) / 3⌋ - 3 * ⌊(k + 2 : ℚ) / 3⌋ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k
        · have h0 : P10128043703620444739.a 0 = 1 := by
            have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 0) (by decide)
            simpa [P10128043703620444739.a] using h
          rw [h0]
          norm_num
        · have h1 : P10128043703620444739.a 1 = 2 := by
            have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 1) (by decide)
            simpa [P10128043703620444739.a] using h
          rw [h1]
          norm_num
        · have h2 : P10128043703620444739.a 2 = 4 := by
            have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 2) (by decide)
            simpa [P10128043703620444739.a] using h
          rw [h2]
          norm_num
      · push_neg at hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        have ihm := ih m (by omega)
        have hrec : P10128043703620444739.a (m + 3) = P10128043703620444739.a m + 7 := by
          have hle : [1, 2, 4].length ≤ m + 3 := by
            show 3 ≤ m + 3
            omega
          have h := SequenceMachineLib.rec_of_le [1, 2, 4] (fun n a => a (n - 3) + 7) hle
          unfold P10128043703620444739.a
          rw [h]
          simp [show m < m + 3 by omega, show m + 3 - 3 = m by omega]
        have hf1 : ⌊((m : ℚ) + 3 + 1) / 3⌋ = ⌊((m : ℚ) + 1) / 3⌋ + 1 := by
          have e : ((m : ℚ) + 3 + 1) / 3 = ((m : ℚ) + 1) / 3 + 1 := by ring
          rw [e, Int.floor_add_one]
        have hf2 : ⌊((m : ℚ) + 3 + 2) / 3⌋ = ⌊((m : ℚ) + 2) / 3⌋ + 1 := by
          have e : ((m : ℚ) + 3 + 2) / 3 = ((m : ℚ) + 2) / 3 + 1 := by ring
          rw [e, Int.floor_add_one]
        rw [hrec]
        push_cast
        rw [hf1, hf2, ihm]
        ring
  simp only [P1352177188727989440.a, SequenceMachineLib.memo_apply, A047350, Nat.add_sub_cancel]
  exact (key n).symm

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n%3)]-3` -/
theorem A047350.P7091954458118917830.correct : A047350.P7091954458118917830.Spec := by
  intro n
  have hf : ∀ j : ℕ, P7091954458118917830.f1 j = Nat.gcd 4 (j % 3) := by
    intro j
    simp [P7091954458118917830.f1]
  have hf0 : P7091954458118917830.f1 0 = 4 := by decide
  have hf1 : P7091954458118917830.f1 1 = 1 := by decide
  have hf2 : P7091954458118917830.f1 2 = 2 := by decide
  have hb0 : A047350.P10128043703620444739.a 0 = 1 := by
    exact SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (show (0 : ℕ) < [1, 2, 4].length by decide)
  have hb1 : A047350.P10128043703620444739.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (show (1 : ℕ) < [1, 2, 4].length by decide)
  have hb2 : A047350.P10128043703620444739.a 2 = 4 := by
    exact SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (show (2 : ℕ) < [1, 2, 4].length by decide)
  have hmain : ∀ n, (∑ j ∈ Finset.range (n + 1), P7091954458118917830.f1 j) = A047350.P10128043703620444739.a n + 3 := by
    intro t
    refine Nat.strong_induction_on t ?_
    intro u ih
    by_cases hu : u < 3
    · interval_cases u
      · simp [Finset.sum_range_succ, hf0, hf1, hf2, hb0, hb1, hb2]
      · simp [Finset.sum_range_succ, hf0, hf1, hf2, hb0, hb1, hb2]
      · simp [Finset.sum_range_succ, hf0, hf1, hf2, hb0, hb1, hb2]
    · have hu3 : 3 ≤ u := by omega
      obtain ⟨m, rfl⟩ : ∃ m, u = m + 3 := ⟨u - 3, by omega⟩
      have ih_m := ih m (by omega)
      have hBstep : A047350.P10128043703620444739.a (m + 3) = A047350.P10128043703620444739.a m + 7 := by
        have hge : [1, 2, 4].length ≤ m + 3 := by
          show (3 : ℕ) ≤ m + 3
          omega
        simp only [A047350.P10128043703620444739.a]
        rw [SequenceMachineLib.rec_of_le _ _ hge]
        simp [show m < m + 3 by omega]
      have hthree : P7091954458118917830.f1 (m + 1) + P7091954458118917830.f1 (m + 2) + P7091954458118917830.f1 (m + 3) = 7 := by
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt := Nat.mod_lt m (show (0 : ℕ) < 3 by norm_num)
          omega
        rcases hmod with hm | hm | hm
        · have e1 : (m + 1) % 3 = 1 := by omega
          have e2 : (m + 2) % 3 = 2 := by omega
          have e3 : (m + 3) % 3 = 0 := by omega
          rw [hf (m + 1), hf (m + 2), hf (m + 3), e1, e2, e3] <;> decide
        · have e1 : (m + 1) % 3 = 2 := by omega
          have e2 : (m + 2) % 3 = 0 := by omega
          have e3 : (m + 3) % 3 = 1 := by omega
          rw [hf (m + 1), hf (m + 2), hf (m + 3), e1, e2, e3] <;> decide
        · have e1 : (m + 1) % 3 = 0 := by omega
          have e2 : (m + 2) % 3 = 1 := by omega
          have e3 : (m + 3) % 3 = 2 := by omega
          rw [hf (m + 1), hf (m + 2), hf (m + 3), e1, e2, e3] <;> decide
      have hdecomp : (∑ j ∈ Finset.range (m + 3 + 1), P7091954458118917830.f1 j) =
          (∑ j ∈ Finset.range (m + 1), P7091954458118917830.f1 j) +
            (P7091954458118917830.f1 (m + 1) + P7091954458118917830.f1 (m + 2) + P7091954458118917830.f1 (m + 3)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] <;> ring
      rw [hdecomp, ih_m, hBstep, hthree] <;> ring
  simp only [P7091954458118917830.a, A047350, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hmain n]
  push_cast <;> ring

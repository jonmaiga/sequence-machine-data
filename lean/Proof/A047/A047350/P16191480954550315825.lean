import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^(((2*n)%(n+1))%3)]` -/
theorem A047350.P16191480954550315825.correct : A047350.P16191480954550315825.Spec := by
  intro n
  have hf : ∀ t : ℕ, P16191480954550315825.f1 (t + 1) = 2 ^ (t % 3) := by
    intro t
    have h1 : 2 * (t + 1) % (t + 1 + 1) = t := by
      have h2 : 2 * (t + 1) = t + (t + 1 + 1) := by omega
      rw [h2]
      simp [Nat.add_mod_left, Nat.mod_eq_of_lt (show t < t + 1 + 1 by omega)]
    simp only [P16191480954550315825.f1, SequenceMachineLib.memo_apply]
    rw [h1]
  have hb0 : P10128043703620444739.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) (n := 0) (by decide)
    simpa [P10128043703620444739.a] using h
  have hb1 : P10128043703620444739.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) (n := 1) (by decide)
    simpa [P10128043703620444739.a] using h
  have hb2 : P10128043703620444739.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) (n := 2) (by decide)
    simpa [P10128043703620444739.a] using h
  have hb_step : ∀ k : ℕ, 3 ≤ k → P10128043703620444739.a k = P10128043703620444739.a (k - 3) + 7 := by
    intro k hk
    have hlen : ([1, 2, 4] : List ℕ).length ≤ k := hk
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) hlen
    simp only [P10128043703620444739.a]
    rw [h]
    simp [show k - 3 < k by omega]
  have ha0 : P16191480954550315825.a 0 = 1 := by
    simp [P16191480954550315825.a, P16191480954550315825.f1, Finset.sum_range_succ]
  have ha1 : P16191480954550315825.a 1 = 2 := by
    simp [P16191480954550315825.a, P16191480954550315825.f1, Finset.sum_range_succ]
  have ha2 : P16191480954550315825.a 2 = 4 := by
    simp [P16191480954550315825.a, P16191480954550315825.f1, Finset.sum_range_succ]
  have main : ∀ k : ℕ, P16191480954550315825.a k = P10128043703620444739.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 3
    · interval_cases k
      · rw [ha0, hb0]
      · rw [ha1, hb1]
      · rw [ha2, hb2]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hsum : P16191480954550315825.f1 (m + 1) + P16191480954550315825.f1 (m + 2) + P16191480954550315825.f1 (m + 3) = 7 := by
        have e1 : P16191480954550315825.f1 (m + 1) = 2 ^ (m % 3) := hf m
        have e2 : P16191480954550315825.f1 (m + 2) = 2 ^ ((m + 1) % 3) := hf (m + 1)
        have e3 : P16191480954550315825.f1 (m + 3) = 2 ^ ((m + 2) % 3) := hf (m + 2)
        rw [e1, e2, e3]
        have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
          omega
        rcases hm with h | h | h
        · have h1 : (m + 1) % 3 = 1 := by omega
          have h2 : (m + 2) % 3 = 2 := by omega
          rw [h, h1, h2]
          norm_num
        · have h1 : (m + 1) % 3 = 2 := by omega
          have h2 : (m + 2) % 3 = 0 := by omega
          rw [h, h1, h2]
          norm_num
        · have h1 : (m + 1) % 3 = 0 := by omega
          have h2 : (m + 2) % 3 = 1 := by omega
          rw [h, h1, h2]
          norm_num
      have hA : P16191480954550315825.a (m + 3) = P16191480954550315825.a m + 7 := by
        have s1 : (∑ j ∈ Finset.range (m + 3 + 1), P16191480954550315825.f1 j) = (∑ j ∈ Finset.range (m + 2 + 1), P16191480954550315825.f1 j) + P16191480954550315825.f1 (m + 3) := Finset.sum_range_succ _ _
        have s2 : (∑ j ∈ Finset.range (m + 2 + 1), P16191480954550315825.f1 j) = (∑ j ∈ Finset.range (m + 1 + 1), P16191480954550315825.f1 j) + P16191480954550315825.f1 (m + 2) := Finset.sum_range_succ _ _
        have s3 : (∑ j ∈ Finset.range (m + 1 + 1), P16191480954550315825.f1 j) = (∑ j ∈ Finset.range (m + 1), P16191480954550315825.f1 j) + P16191480954550315825.f1 (m + 1) := Finset.sum_range_succ _ _
        simp only [P16191480954550315825.a, SequenceMachineLib.memo_apply]
        rw [s1, s2, s3]
        omega
      have hB := hb_step (m + 3) (by omega)
      rw [show m + 3 - 3 = m by omega] at hB
      rw [hA, hB, IH m (by omega)]
  have hn := main n
  simp only [A047350, Nat.add_sub_cancel]
  exact_mod_cast hn

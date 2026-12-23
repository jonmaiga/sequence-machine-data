import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047201.P14651905834245633689.correct : A047201.P14651905834245633689.Spec := by
  show ∀ n, (P14651905834245633689.a n : ℤ) = A047201 (n + 1)
  have hf0 : P14651905834245633689.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 0) (by decide)
    simpa [P14651905834245633689.f1] using h
  have hf1 : P14651905834245633689.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 1) (by decide)
    simpa [P14651905834245633689.f1] using h
  have hf2 : P14651905834245633689.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 2) (by decide)
    simpa [P14651905834245633689.f1] using h
  have hf3 : P14651905834245633689.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 3) (by decide)
    simpa [P14651905834245633689.f1] using h
  have hf4 : P14651905834245633689.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := 4) (by decide)
    simpa [P14651905834245633689.f1] using h
  have hstep : ∀ n, 5 ≤ n →
      P14651905834245633689.f1 n =
        SequenceMachineLib.digitalRoot (P14651905834245633689.f1 (n - 4) : ℤ) := by
    intro n hn
    have hlen : ([1, 1, 1, 1, 2] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 1, 1, 1, 2]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 4) : ℤ)) (n := n) hlen
    simpa [P14651905834245633689.f1, hlt] using h
  have hf : ∀ n, P14651905834245633689.f1 n = if n % 4 = 0 ∧ n ≠ 0 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 5 ≤ n
        · rw [hstep n hn, ih (n - 4) (by omega)]
          by_cases hm : n % 4 = 0
          · have hm2 : (n - 4) % 4 = 0 ∧ n - 4 ≠ 0 := by
              constructor <;> omega
            have hmn : n % 4 = 0 ∧ n ≠ 0 := by
              constructor <;> omega
            rw [if_pos hm2, if_pos hmn]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hm2 : ¬ ((n - 4) % 4 = 0 ∧ n - 4 ≠ 0) := by
              intro hcon
              apply hm
              have h1 := hcon.1
              omega
            have hmn : ¬ (n % 4 = 0 ∧ n ≠ 0) := by
              intro hcon
              apply hm
              exact hcon.1
            rw [if_neg hm2, if_neg hmn]
            norm_num [SequenceMachineLib.digitalRoot]
        · have hn5 : n < 5 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
          · rw [hf4]; norm_num
  have hblock : ∀ m, P14651905834245633689.f1 (m + 1) + P14651905834245633689.f1 (m + 2) +
      P14651905834245633689.f1 (m + 3) + P14651905834245633689.f1 (m + 4) = 5 := by
    intro m
    rw [hf (m + 1), hf (m + 2), hf (m + 3), hf (m + 4)]
    split_ifs <;> omega
  have ha : ∀ n, P14651905834245633689.a n =
      ∑ j ∈ Finset.range (n + 1), P14651905834245633689.f1 j := by
    intro n
    simp [P14651905834245633689.a]
  have hsumstep : ∀ m, P14651905834245633689.a (m + 4) = P14651905834245633689.a m + 5 := by
    intro m
    have hb := hblock m
    simp only [ha, Finset.sum_range_succ]
    omega
  have hA : ∀ n, A047201 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 4) / 4⌋ := by
    intro n
    simp [A047201, A047201.P7922111329250007855.a]
  have hAstep : ∀ m, A047201 (m + 4 + 1) = A047201 (m + 1) + 5 := by
    intro m
    rw [hA (m + 4), hA m]
    have hrat : (((m + 4 : ℕ) : ℚ) + 4) / 4 = (((m : ℚ) + 4) / 4) + ((1 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hrat, Int.floor_add_intCast]
    push_cast
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 4 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih_m := ih m (by omega)
        rw [hAstep m]
        have hcast : (P14651905834245633689.a (m + 4) : ℤ) =
            (P14651905834245633689.a m : ℤ) + 5 := by
          have h := hsumstep m
          omega
        rw [hcast, ih_m]
      · have hn4 : n < 4 := by omega
        interval_cases n
        · norm_num [ha, hA, Finset.sum_range_succ, hf0]
        · norm_num [ha, hA, Finset.sum_range_succ, hf0, hf1]
        · norm_num [ha, hA, Finset.sum_range_succ, hf0, hf1, hf2]
        · norm_num [ha, hA, Finset.sum_range_succ, hf0, hf1, hf2, hf3]

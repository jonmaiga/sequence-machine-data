import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047292.P12367149909134811395.correct : A047292.P12367149909134811395.Spec := by
  show ∀ n, (P12367149909134811395.a n : ℤ) = A047292 (n + 1)
  have hf0 : P12367149909134811395.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 2, 2, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P12367149909134811395.f1] using h
  have hf1 : P12367149909134811395.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 2, 2, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P12367149909134811395.f1] using h
  have hf2 : P12367149909134811395.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 2, 2, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P12367149909134811395.f1] using h
  have hf3 : P12367149909134811395.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [2, 2, 2, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P12367149909134811395.f1] using h
  have hstep : ∀ n, 4 ≤ n →
      P12367149909134811395.f1 n =
        SequenceMachineLib.digitalRoot (P12367149909134811395.f1 (n - 3) : ℤ) := by
    intro n hn
    have hlen : ([2, 2, 2, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [2, 2, 2, 3]
      (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := n) hlen
    simpa [P12367149909134811395.f1, hlt] using h
  have hf : ∀ n, P12367149909134811395.f1 n =
      if n % 3 = 0 ∧ 0 < n then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases hn : 4 ≤ n
        · rw [hstep n hn, ih (n - 3) (by omega)]
          by_cases hm : n % 3 = 0
          · have hm2 : (n - 3) % 3 = 0 ∧ 0 < n - 3 := ⟨by omega, by omega⟩
            have hm1 : n % 3 = 0 ∧ 0 < n := ⟨hm, by omega⟩
            rw [if_pos hm2, if_pos hm1]
            norm_num [SequenceMachineLib.digitalRoot]
          · have hm2 : ¬ ((n - 3) % 3 = 0 ∧ 0 < n - 3) := by
              rintro ⟨h1, h2⟩
              apply hm
              omega
            have hm1 : ¬ (n % 3 = 0 ∧ 0 < n) := by
              rintro ⟨h1, h2⟩
              exact hm h1
            rw [if_neg hm2, if_neg hm1]
            norm_num [SequenceMachineLib.digitalRoot]
        · have hn4 : n < 4 := by omega
          interval_cases n
          · rw [hf0]; norm_num
          · rw [hf1]; norm_num
          · rw [hf2]; norm_num
          · rw [hf3]; norm_num
  have hfpos : ∀ n, 0 < n → P12367149909134811395.f1 n =
      if n % 3 = 0 then 3 else 2 := by
    intro n hn
    rw [hf n]
    by_cases hm : n % 3 = 0
    · rw [if_pos ⟨hm, hn⟩, if_pos hm]
    · rw [if_neg (fun h => hm h.1), if_neg hm]
  have hblock : ∀ m, P12367149909134811395.f1 (m + 1) +
      P12367149909134811395.f1 (m + 2) + P12367149909134811395.f1 (m + 3) = 7 := by
    intro m
    rw [hfpos (m + 1) (by omega), hfpos (m + 2) (by omega), hfpos (m + 3) (by omega)]
    split_ifs <;> omega
  have ha : ∀ n, P12367149909134811395.a n =
      ∑ j ∈ Finset.range (n + 1), P12367149909134811395.f1 j := by
    intro n
    simp [P12367149909134811395.a]
  have hsumstep : ∀ m, P12367149909134811395.a (m + 3) =
      P12367149909134811395.a m + 7 := by
    intro m
    have hb := hblock m
    simp only [ha, Finset.sum_range_succ]
    omega
  have hA : ∀ n, A047292 (n + 1) = ⌊(7 * (n : ℚ) + 6) / 3⌋ := by
    intro n
    simp only [A047292, A047292.P3975331011880897353.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  have hAstep : ∀ m, A047292 ((m + 3) + 1) = A047292 (m + 1) + 7 := by
    intro m
    rw [hA (m + 3), hA m]
    have hrat : (7 * ((m + 3 : ℕ) : ℚ) + 6) / 3 =
        (7 * (m : ℚ) + 6) / 3 + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hrat, Int.floor_add_intCast]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : 3 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih_m := ih m (by omega)
        rw [hAstep m]
        have hcast : (P12367149909134811395.a (m + 3) : ℤ) =
            (P12367149909134811395.a m : ℤ) + 7 := by
          have h := hsumstep m
          omega
        rw [hcast, ih_m]
      · have hn3 : n < 3 := by omega
        interval_cases n
        · norm_num [ha, hA, Finset.sum_range_succ, hf0]
        · norm_num [ha, hA, Finset.sum_range_succ, hf0, hf1]
        · norm_num [ha, hA, Finset.sum_range_succ, hf0, hf1, hf2]

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[n+1])]-1` -/
theorem A047273.P17521181888740319304.correct : A047273.P17521181888740319304.Spec := by
  have hf_two : ∀ j : ℕ, P17521181888740319304.f2 j = j + 1 := by
    intro j
    simp [P17521181888740319304.f2]
  have hf_0 : P17521181888740319304.f1 0 = 1 := by
    norm_num [P17521181888740319304.f1, P17521181888740319304.f2, Finset.sum_range_succ]
  have hf_1 : P17521181888740319304.f1 1 = 1 := by
    norm_num [P17521181888740319304.f1, P17521181888740319304.f2, Finset.sum_range_succ]
  have hf_2 : P17521181888740319304.f1 2 = 2 := by
    norm_num [P17521181888740319304.f1, P17521181888740319304.f2, Finset.sum_range_succ]
  have hf_3 : P17521181888740319304.f1 3 = 2 := by
    norm_num [P17521181888740319304.f1, P17521181888740319304.f2, Finset.sum_range_succ]
  have hgcd_add : ∀ x t : ℕ, Nat.gcd 2 (x + 2 * t) = Nat.gcd 2 x := by
    intro x t
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_left _ _
      · have h1 : (Nat.gcd 2 (x + 2 * t) : ℤ) ∣ ((x + 2 * t : ℕ) : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right 2 (x + 2 * t)
        have h2 : (Nat.gcd 2 (x + 2 * t) : ℤ) ∣ ((2 * t : ℕ) : ℤ) := by
          exact_mod_cast dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (x + 2 * t)) t
        have hsub := dvd_sub h1 h2
        have hcast : ((x + 2 * t : ℕ) : ℤ) - ((2 * t : ℕ) : ℤ) = (x : ℤ) := by
          push_cast
          ring
        rw [hcast] at hsub
        exact_mod_cast hsub
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_left _ _
      · have h1 : Nat.gcd 2 x ∣ x := Nat.gcd_dvd_right _ _
        have h2 : Nat.gcd 2 x ∣ 2 * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t
        exact dvd_add h1 h2
  have hsum4 : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 5), P17521181888740319304.f2 j) =
      (∑ j ∈ Finset.range (m + 1), P17521181888740319304.f2 j) + (4 * m + 14) := by
    intro m
    rw [(show m + 5 = (m + 4) + 1 by omega), Finset.sum_range_succ, hf_two (m + 4), (show m + 4 = (m + 3) + 1 by omega), Finset.sum_range_succ, hf_two (m + 3), (show m + 3 = (m + 2) + 1 by omega), Finset.sum_range_succ, hf_two (m + 2), (show m + 2 = (m + 1) + 1 by omega), Finset.sum_range_succ, hf_two (m + 1)]
    ring
  have hfper : ∀ m : ℕ, P17521181888740319304.f1 (m + 4) = P17521181888740319304.f1 m := by
    intro m
    have hdecomp : (∑ j ∈ Finset.range (m + 5), P17521181888740319304.f2 j) =
        (∑ j ∈ Finset.range (m + 1), P17521181888740319304.f2 j) + 2 * (2 * m + 7) := by
      rw [hsum4 m]
      ring
    simp only [P17521181888740319304.f1, SequenceMachineLib.memo_apply]
    show Nat.gcd 2 (∑ j ∈ Finset.range (m + 5), P17521181888740319304.f2 j) =
      Nat.gcd 2 (∑ j ∈ Finset.range (m + 1), P17521181888740319304.f2 j)
    rw [hdecomp, hgcd_add]
  have hf_4 : P17521181888740319304.f1 4 = 1 := by
    simpa [hf_0] using hfper 0
  have hf_5 : P17521181888740319304.f1 5 = 1 := by
    simpa [hf_1] using hfper 1
  have hf_6 : P17521181888740319304.f1 6 = 2 := by
    simpa [hf_2] using hfper 2
  have hf_7 : P17521181888740319304.f1 7 = 2 := by
    simpa [hf_3] using hfper 3
  have hpair : ∀ m : ℕ, P17521181888740319304.f1 (m + 4) + P17521181888740319304.f1 (m + 2) =
      P17521181888740319304.f1 (m + 3) + P17521181888740319304.f1 (m + 1) := by
    have hQ : ∀ m : ℕ,
        (P17521181888740319304.f1 (m + 4) + P17521181888740319304.f1 (m + 2) =
          P17521181888740319304.f1 (m + 3) + P17521181888740319304.f1 (m + 1)) ∧
        (P17521181888740319304.f1 (m + 1 + 4) + P17521181888740319304.f1 (m + 1 + 2) =
          P17521181888740319304.f1 (m + 1 + 3) + P17521181888740319304.f1 (m + 1 + 1)) ∧
        (P17521181888740319304.f1 (m + 2 + 4) + P17521181888740319304.f1 (m + 2 + 2) =
          P17521181888740319304.f1 (m + 2 + 3) + P17521181888740319304.f1 (m + 2 + 1)) ∧
        (P17521181888740319304.f1 (m + 3 + 4) + P17521181888740319304.f1 (m + 3 + 2) =
          P17521181888740319304.f1 (m + 3 + 3) + P17521181888740319304.f1 (m + 3 + 1)) := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hf_0, hf_1, hf_2, hf_3, hf_4, hf_5, hf_6, hf_7]
      | succ m ih =>
        refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2, ?_⟩
        show P17521181888740319304.f1 (m + 8) + P17521181888740319304.f1 (m + 6) =
          P17521181888740319304.f1 (m + 7) + P17521181888740319304.f1 (m + 5)
        have p8 : P17521181888740319304.f1 (m + 8) = P17521181888740319304.f1 (m + 4) := hfper (m + 4)
        have p6 : P17521181888740319304.f1 (m + 6) = P17521181888740319304.f1 (m + 2) := hfper (m + 2)
        have p7 : P17521181888740319304.f1 (m + 7) = P17521181888740319304.f1 (m + 3) := hfper (m + 3)
        have p5 : P17521181888740319304.f1 (m + 5) = P17521181888740319304.f1 (m + 1) := hfper (m + 1)
        rw [p8, p6, p7, p5]
        exact ih.1
    intro m
    exact (hQ m).1
  have hstep : ∀ n : ℕ, P17521181888740319304.a (n + 1) =
      P17521181888740319304.a n + (P17521181888740319304.f1 (n + 1) : ℤ) := by
    intro n
    simp only [P17521181888740319304.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Nat.cast_add]
    ring
  have hA_0 : P17521181888740319304.a 0 = 0 := by
    simp only [P17521181888740319304.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf_0]; norm_num
  have hA_1 : P17521181888740319304.a 1 = 1 := by
    simpa [hA_0, hf_1] using hstep 0
  have hA_2 : P17521181888740319304.a 2 = 3 := by
    simpa [hA_1, hf_2] using hstep 1
  have hA_3 : P17521181888740319304.a 3 = 5 := by
    simpa [hA_2, hf_3] using hstep 2
  have hArec : ∀ m : ℕ, P17521181888740319304.a (m + 4) =
      2 * P17521181888740319304.a (m + 3) - 2 * P17521181888740319304.a (m + 2) +
      2 * P17521181888740319304.a (m + 1) - P17521181888740319304.a m := by
    intro m
    have e1 : P17521181888740319304.a (m + 1) = P17521181888740319304.a m +
        (P17521181888740319304.f1 (m + 1) : ℤ) := hstep m
    have e2 : P17521181888740319304.a (m + 2) = P17521181888740319304.a (m + 1) +
        (P17521181888740319304.f1 (m + 2) : ℤ) := hstep (m + 1)
    have e3 : P17521181888740319304.a (m + 3) = P17521181888740319304.a (m + 2) +
        (P17521181888740319304.f1 (m + 3) : ℤ) := hstep (m + 2)
    have e4 : P17521181888740319304.a (m + 4) = P17521181888740319304.a (m + 3) +
        (P17521181888740319304.f1 (m + 4) : ℤ) := hstep (m + 3)
    have hpz : (P17521181888740319304.f1 (m + 4) : ℤ) + (P17521181888740319304.f1 (m + 2) : ℤ) =
        (P17521181888740319304.f1 (m + 3) : ℤ) + (P17521181888740319304.f1 (m + 1) : ℤ) := by
      exact_mod_cast hpair m
    rw [e4, e3, e2, e1]
    linarith [hpz]
  have hB_0 : A047273.P5050912492785340480.a 0 = 0 := by
    have hlen0 : (0 : ℕ) < ([0, 1, 3, 5] : List ℤ).length := by decide
    simp only [A047273.P5050912492785340480.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen0]
    rfl
  have hB_1 : A047273.P5050912492785340480.a 1 = 1 := by
    have hlen1 : (1 : ℕ) < ([0, 1, 3, 5] : List ℤ).length := by decide
    simp only [A047273.P5050912492785340480.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen1]
    rfl
  have hB_2 : A047273.P5050912492785340480.a 2 = 3 := by
    have hlen2 : (2 : ℕ) < ([0, 1, 3, 5] : List ℤ).length := by decide
    simp only [A047273.P5050912492785340480.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen2]
    rfl
  have hB_3 : A047273.P5050912492785340480.a 3 = 5 := by
    have hlen3 : (3 : ℕ) < ([0, 1, 3, 5] : List ℤ).length := by decide
    simp only [A047273.P5050912492785340480.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlen3]
    rfl
  have hBrec : ∀ m : ℕ, A047273.P5050912492785340480.a (m + 4) =
      2 * A047273.P5050912492785340480.a (m + 3) - 2 * A047273.P5050912492785340480.a (m + 2) +
      2 * A047273.P5050912492785340480.a (m + 1) - A047273.P5050912492785340480.a m := by
    intro m
    have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    have c1 : m + 3 < m + 4 := by omega
    have c2 : m + 2 < m + 4 := by omega
    have c3 : m + 1 < m + 4 := by omega
    have c4 : m < m + 4 := by omega
    simp only [A047273.P5050912492785340480.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [e1, e2, e3, e4, c1, c2, c3, c4]
  have hmain : ∀ n : ℕ, P17521181888740319304.a n = A047273.P5050912492785340480.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hA_0, hB_0]
        · rw [hA_1, hB_1]
        · rw [hA_2, hB_2]
        · rw [hA_3, hB_3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [hArec m, hBrec m, ih (m + 3) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
  intro n
  simpa [A047273] using hmain n

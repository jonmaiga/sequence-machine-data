import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[∑[n]])]-1` -/
theorem A047294.P6001429295961399238.correct : A047294.P6001429295961399238.Spec := by
  intro n
  have hf3 : ∀ j : ℕ, P6001429295961399238.f3 j = j := by
    intro j
    simp [P6001429295961399238.f3]
  have hf2_zero : P6001429295961399238.f2 0 = 0 := by
    simp only [P6001429295961399238.f2, SequenceMachineLib.memo_apply, hf3,
      Finset.sum_range_succ, Finset.sum_range_zero, add_zero]
  have hf2_succ : ∀ k : ℕ, P6001429295961399238.f2 (k + 1) =
      P6001429295961399238.f2 k + (k + 1) := by
    intro k
    simp only [P6001429295961399238.f2, SequenceMachineLib.memo_apply, hf3]
    rw [Finset.sum_range_succ]
  have hf2two : ∀ k : ℕ, 2 * P6001429295961399238.f2 k = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp [hf2_zero]
    | succ k ih =>
      rw [hf2_succ]
      ring_nf at ih ⊢
      omega
  have hf2_1 : P6001429295961399238.f2 1 = 1 := by
    simpa [hf2_zero] using hf2_succ 0
  have hf2_2 : P6001429295961399238.f2 2 = 3 := by
    simpa [hf2_1] using hf2_succ 1
  have hf2_3 : P6001429295961399238.f2 3 = 6 := by
    simpa [hf2_2] using hf2_succ 2
  have hf2_4 : P6001429295961399238.f2 4 = 10 := by
    simpa [hf2_3] using hf2_succ 3
  have hs0 : (∑ j ∈ Finset.range (0 + 1), P6001429295961399238.f2 j) = 0 := by
    rw [Finset.sum_range_succ]
    simp [hf2_zero]
  have hs1 : (∑ j ∈ Finset.range (1 + 1), P6001429295961399238.f2 j) = 1 := by
    rw [Finset.sum_range_succ, hs0, hf2_1]
  have hs2 : (∑ j ∈ Finset.range (2 + 1), P6001429295961399238.f2 j) = 4 := by
    rw [Finset.sum_range_succ, hs1, hf2_2]
  have hs3 : (∑ j ∈ Finset.range (3 + 1), P6001429295961399238.f2 j) = 10 := by
    rw [Finset.sum_range_succ, hs2, hf2_3]
  have hs4 : (∑ j ∈ Finset.range (4 + 1), P6001429295961399238.f2 j) = 20 := by
    rw [Finset.sum_range_succ, hs3, hf2_4]
  have hf1_0 : P6001429295961399238.f1 0 = 2 := by
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    rw [hs0]
    norm_num
  have hf1_1 : P6001429295961399238.f1 1 = 1 := by
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    rw [hs1]
    norm_num
  have hf1_2 : P6001429295961399238.f1 2 = 2 := by
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    rw [hs2]
    norm_num
  have hf1_3 : P6001429295961399238.f1 3 = 2 := by
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    rw [hs3]
    norm_num
  have hf1_4 : P6001429295961399238.f1 4 = 2 := by
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    rw [hs4]
    norm_num
  have hf1per : ∀ n : ℕ, P6001429295961399238.f1 (n + 4) =
      P6001429295961399238.f1 n := by
    intro n
    have e0 := hf2two (n + 1)
    have e1 := hf2two (n + 2)
    have e2 := hf2two (n + 3)
    have e3 := hf2two (n + 4)
    have hblock : P6001429295961399238.f2 (n + 1) +
        P6001429295961399238.f2 (n + 2) + P6001429295961399238.f2 (n + 3) +
        P6001429295961399238.f2 (n + 4) =
        2 * ((n + 1) ^ 2 + 4 * (n + 1) + 5) := by
      ring_nf at e0 e1 e2 e3 ⊢
      omega
    have s1 : (∑ j ∈ Finset.range (n + 4 + 1), P6001429295961399238.f2 j) =
        (∑ j ∈ Finset.range (n + 4), P6001429295961399238.f2 j) +
        P6001429295961399238.f2 (n + 4) :=
      Finset.sum_range_succ _ _
    have s2 : (∑ j ∈ Finset.range (n + 4), P6001429295961399238.f2 j) =
        (∑ j ∈ Finset.range (n + 3), P6001429295961399238.f2 j) +
        P6001429295961399238.f2 (n + 3) :=
      Finset.sum_range_succ _ _
    have s3 : (∑ j ∈ Finset.range (n + 3), P6001429295961399238.f2 j) =
        (∑ j ∈ Finset.range (n + 2), P6001429295961399238.f2 j) +
        P6001429295961399238.f2 (n + 2) :=
      Finset.sum_range_succ _ _
    have s4 : (∑ j ∈ Finset.range (n + 2), P6001429295961399238.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P6001429295961399238.f2 j) +
        P6001429295961399238.f2 (n + 1) :=
      Finset.sum_range_succ _ _
    have hsum : (∑ j ∈ Finset.range (n + 4 + 1), P6001429295961399238.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P6001429295961399238.f2 j) +
        (P6001429295961399238.f2 (n + 1) + P6001429295961399238.f2 (n + 2) +
        P6001429295961399238.f2 (n + 3) + P6001429295961399238.f2 (n + 4)) := by
      rw [s1, s2, s3, s4]
      ring
    have hmod : (∑ j ∈ Finset.range (n + 4 + 1), P6001429295961399238.f2 j) % 2 =
        (∑ j ∈ Finset.range (n + 1), P6001429295961399238.f2 j) % 2 := by
      omega
    have hgcd_eq : ∀ x y : ℕ, x % 2 = y % 2 → Nat.gcd 2 x = Nat.gcd 2 y := by
      intro x y hxy
      conv_lhs => rw [Nat.gcd_rec]
      conv_rhs => rw [Nat.gcd_rec]
      rw [hxy]
    simp only [P6001429295961399238.f1, SequenceMachineLib.memo_apply]
    exact hgcd_eq _ _ hmod
  have hc_succ : ∀ k : ℕ, P6001429295961399238.a (k + 1) =
      P6001429295961399238.a k + (P6001429295961399238.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P6001429295961399238.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hc_pred : ∀ n : ℕ, 1 ≤ n → P6001429295961399238.a n =
      P6001429295961399238.a (n - 1) + (P6001429295961399238.f1 n : ℤ) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using hc_succ k
  have hc0 : P6001429295961399238.a 0 = 1 := by
    simp only [P6001429295961399238.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf1_0]
    norm_num
  have hc1 : P6001429295961399238.a 1 = 2 := by
    simpa [hc0, hf1_1] using hc_succ 0
  have hc2 : P6001429295961399238.a 2 = 4 := by
    simpa [hc1, hf1_2] using hc_succ 1
  have hc3 : P6001429295961399238.a 3 = 6 := by
    simpa [hc2, hf1_3] using hc_succ 2
  have hc4 : P6001429295961399238.a 4 = 8 := by
    simpa [hc3, hf1_4] using hc_succ 3
  have hb0 : P7003508793639367296.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 0 < ([1, 2, 4, 6, 8] : List ℤ).length by decide)
    simpa [P7003508793639367296.a] using h
  have hb1 : P7003508793639367296.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 1 < ([1, 2, 4, 6, 8] : List ℤ).length by decide)
    simpa [P7003508793639367296.a] using h
  have hb2 : P7003508793639367296.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 2 < ([1, 2, 4, 6, 8] : List ℤ).length by decide)
    simpa [P7003508793639367296.a] using h
  have hb3 : P7003508793639367296.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 3 < ([1, 2, 4, 6, 8] : List ℤ).length by decide)
    simpa [P7003508793639367296.a] using h
  have hb4 : P7003508793639367296.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 4 < ([1, 2, 4, 6, 8] : List ℤ).length by decide)
    simpa [P7003508793639367296.a] using h
  have hb_step : ∀ n : ℕ, 5 ≤ n → P7003508793639367296.a n =
      P7003508793639367296.a (n - 1) + P7003508793639367296.a (n - 4) -
      P7003508793639367296.a (n - 5) := by
    intro n hn
    have hlen : ([1, 2, 4, 6, 8] : List ℤ).length ≤ n := by
      simp
      exact hn
    simp only [P7003508793639367296.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
      if_pos (show n - 5 < n by omega)]
  have main : ∀ n : ℕ, P6001429295961399238.a n =
      P7003508793639367296.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : 5 ≤ n
    · have ih1 : P6001429295961399238.a (n - 1) =
          P7003508793639367296.a (n - 1) := ih (n - 1) (by omega)
      have ih4 : P6001429295961399238.a (n - 4) =
          P7003508793639367296.a (n - 4) := ih (n - 4) (by omega)
      have ih5 : P6001429295961399238.a (n - 5) =
          P7003508793639367296.a (n - 5) := ih (n - 5) (by omega)
      rw [hb_step n hn, ← ih1, ← ih4, ← ih5]
      have e_n := hc_pred n (by omega)
      have e_4 := hc_pred (n - 4) (by omega)
      have hsub : n - 4 - 1 = n - 5 := by omega
      rw [hsub] at e_4
      have hper := hf1per (n - 4)
      have hper4 : n - 4 + 4 = n := by omega
      rw [hper4] at hper
      have hperZ : (P6001429295961399238.f1 n : ℤ) =
          (P6001429295961399238.f1 (n - 4) : ℤ) := by
        exact_mod_cast hper
      omega
    · have hnlt : n < 5 := by omega
      interval_cases n <;>
        simp [hc0, hc1, hc2, hc3, hc4, hb0, hb1, hb2, hb3, hb4]
  have hmain := main n
  simpa [A047294] using hmain

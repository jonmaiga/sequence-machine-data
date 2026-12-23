import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(∑[∑[n]]+1)%2]+n` -/
theorem A047294.P11331730648383686650.correct : A047294.P11331730648383686650.Spec := by
  unfold P11331730648383686650.Spec
  have hf3 : ∀ k, P11331730648383686650.f3 k = k := by
    intro k
    simp [P11331730648383686650.f3]
  have hf2_succ : ∀ k, P11331730648383686650.f2 (k + 1) =
      P11331730648383686650.f2 k + (k + 1) := by
    intro k
    show (∑ j ∈ Finset.range (k + 1 + 1), P11331730648383686650.f3 j) =
      (∑ j ∈ Finset.range (k + 1), P11331730648383686650.f3 j) + (k + 1)
    rw [Finset.sum_range_succ, hf3 (k + 1)]
  have hf2_double : ∀ k, 2 * P11331730648383686650.f2 k = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp [P11331730648383686650.f2, P11331730648383686650.f3]
    | succ k ih =>
      calc
        2 * P11331730648383686650.f2 (k + 1) =
            2 * P11331730648383686650.f2 k + 2 * (k + 1) := by
          rw [hf2_succ k]; ring
        _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
        _ = (k + 1) * ((k + 1) + 1) := by ring
  have hsum4_even : ∀ k, ∃ t, P11331730648383686650.f2 (k + 1) +
      P11331730648383686650.f2 (k + 2) + P11331730648383686650.f2 (k + 3) +
      P11331730648383686650.f2 (k + 4) = 2 * t := by
    intro k
    have key : 2 * (P11331730648383686650.f2 (k + 1) +
        P11331730648383686650.f2 (k + 2) + P11331730648383686650.f2 (k + 3) +
        P11331730648383686650.f2 (k + 4)) = 2 * (2 * (k ^ 2 + 6 * k + 10)) := by
      calc
        2 * (P11331730648383686650.f2 (k + 1) + P11331730648383686650.f2 (k + 2) +
            P11331730648383686650.f2 (k + 3) + P11331730648383686650.f2 (k + 4)) =
            2 * P11331730648383686650.f2 (k + 1) + 2 * P11331730648383686650.f2 (k + 2) +
            2 * P11331730648383686650.f2 (k + 3) + 2 * P11331730648383686650.f2 (k + 4) := by ring
        _ = (k + 1) * ((k + 1) + 1) + (k + 2) * ((k + 2) + 1) +
            (k + 3) * ((k + 3) + 1) + (k + 4) * ((k + 4) + 1) := by
          rw [hf2_double (k + 1), hf2_double (k + 2), hf2_double (k + 3), hf2_double (k + 4)]
        _ = 2 * (2 * (k ^ 2 + 6 * k + 10)) := by ring
    refine ⟨k ^ 2 + 6 * k + 10, ?_⟩
    omega
  have hf1per : ∀ n, P11331730648383686650.f1 (n + 4) =
      P11331730648383686650.f1 n := by
    intro n
    obtain ⟨t, ht⟩ := hsum4_even n
    have hT : (∑ j ∈ Finset.range (n + 4 + 1), P11331730648383686650.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P11331730648383686650.f2 j) +
        (P11331730648383686650.f2 (n + 1) + P11331730648383686650.f2 (n + 2) +
        P11331730648383686650.f2 (n + 3) + P11331730648383686650.f2 (n + 4)) := by
      simp only [Finset.sum_range_succ]; ring
    show ((∑ j ∈ Finset.range (n + 4 + 1), P11331730648383686650.f2 j) + 1) % 2 =
      ((∑ j ∈ Finset.range (n + 1), P11331730648383686650.f2 j) + 1) % 2
    rw [hT, ht]
    omega
  have hLrec : ∀ k, (P11331730648383686650.a (k + 5) : ℤ) =
      (P11331730648383686650.a (k + 4) : ℤ) + (P11331730648383686650.a (k + 1) : ℤ) -
      (P11331730648383686650.a k : ℤ) := by
    intro k
    have hper : P11331730648383686650.f1 (k + 5) =
        P11331730648383686650.f1 (k + 1) := by
      rw [show k + 5 = k + 1 + 4 by ring]
      exact hf1per (k + 1)
    have hs1 : (∑ j ∈ Finset.range (k + 5 + 1), P11331730648383686650.f1 j) =
        (∑ j ∈ Finset.range (k + 4 + 1), P11331730648383686650.f1 j) +
        P11331730648383686650.f1 (k + 5) := Finset.sum_range_succ _ _
    have hs2 : (∑ j ∈ Finset.range (k + 1 + 1), P11331730648383686650.f1 j) =
        (∑ j ∈ Finset.range (k + 1), P11331730648383686650.f1 j) +
        P11331730648383686650.f1 (k + 1) := Finset.sum_range_succ _ _
    simp only [P11331730648383686650.a, SequenceMachineLib.memo_apply]
    rw [hs1, hs2, hper]
    push_cast
    ring
  have hA : ∀ m, A047294 (m + 1) = A047294.P7003508793639367296.a m := by
    intro m
    simp [A047294]
  have hb_step : ∀ k, A047294.P7003508793639367296.a (k + 5) =
      A047294.P7003508793639367296.a (k + 4) +
      A047294.P7003508793639367296.a (k + 1) -
      A047294.P7003508793639367296.a k := by
    intro k
    have hlen : ([1, 2, 4, 6, 8] : List ℤ).length = 5 := rfl
    have hle : ([1, 2, 4, 6, 8] : List ℤ).length ≤ k + 5 := by
      rw [hlen]; omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
    have c1 : k + 5 - 1 = k + 4 := by omega
    have c2 : k + 5 - 4 = k + 1 := by omega
    have c3 : k + 5 - 5 = k := by omega
    have p1 : k + 4 < k + 5 := by omega
    have p2 : k + 1 < k + 5 := by omega
    have p3 : k < k + 5 := by omega
    simpa [A047294.P7003508793639367296.a, c1, c2, c3, p1, p2, p3] using h
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases h5 : n < 5
  · interval_cases n <;> norm_num [P11331730648383686650.a, P11331730648383686650.f1,
      P11331730648383686650.f2, P11331730648383686650.f3, A047294,
      A047294.P7003508793639367296.a, SequenceMachineLib.rec_of_lt,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have ih4 := ih (k + 4) (by omega)
    have ih1 := ih (k + 1) (by omega)
    have ih0 := ih k (by omega)
    simp only [hA] at ih4 ih1 ih0
    rw [hA (k + 5), hb_step k, hLrec k, ih4, ih1, ih0]

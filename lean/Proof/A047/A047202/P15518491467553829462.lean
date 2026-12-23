import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047202.P15518491467553829462.correct : A047202.P15518491467553829462.Spec := by
  have hland : ∀ x : ℕ, x ≤ 3 → Nat.land 3 x = x := by
    intro x hx
    interval_cases x <;> decide
  have hf0 : P15518491467553829462.f1 0 = 2 := by
    have h0 : (0 : ℕ) < ([2, 1, 1, 3] : List ℕ).length := by decide
    unfold P15518491467553829462.f1
    rw [SequenceMachineLib.rec_of_lt _ _ h0]
    rfl
  have hf1 : P15518491467553829462.f1 1 = 1 := by
    have h1 : (1 : ℕ) < ([2, 1, 1, 3] : List ℕ).length := by decide
    unfold P15518491467553829462.f1
    rw [SequenceMachineLib.rec_of_lt _ _ h1]
    rfl
  have hf2 : P15518491467553829462.f1 2 = 1 := by
    have h2 : (2 : ℕ) < ([2, 1, 1, 3] : List ℕ).length := by decide
    unfold P15518491467553829462.f1
    rw [SequenceMachineLib.rec_of_lt _ _ h2]
    rfl
  have hf3 : P15518491467553829462.f1 3 = 3 := by
    have h3 : (3 : ℕ) < ([2, 1, 1, 3] : List ℕ).length := by decide
    unfold P15518491467553829462.f1
    rw [SequenceMachineLib.rec_of_lt _ _ h3]
    rfl
  have hf_step_land : ∀ n : ℕ, 4 ≤ n → P15518491467553829462.f1 n = Nat.land 3 (P15518491467553829462.f1 (n - 3)) := by
    intro n hn
    have hle : ([2, 1, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    unfold P15518491467553829462.f1
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [show n - 3 < n by omega]
  have hf_formula : ∀ n : ℕ, P15518491467553829462.f1 n = if n = 0 then 2 else if n % 3 = 0 then 3 else 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 4
    · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
    · have hn4 : 4 ≤ n := by omega
      rw [hf_step_land n hn4, IH (n - 3) (by omega)]
      have hne : n ≠ 0 := by omega
      have hne3 : n - 3 ≠ 0 := by omega
      have hmod : (n - 3) % 3 = n % 3 := by omega
      by_cases hm : n % 3 = 0
      · simp [hne, hne3, hm, hmod, show Nat.land 3 3 = 3 by decide]
      · simp [hne, hne3, hm, hmod, show Nat.land 3 1 = 1 by decide]
  have hf_bound : ∀ n : ℕ, P15518491467553829462.f1 n ≤ 3 := by
    intro n
    rw [hf_formula n]
    split_ifs <;> norm_num
  have hf_step : ∀ n : ℕ, 4 ≤ n → P15518491467553829462.f1 n = P15518491467553829462.f1 (n - 3) := by
    intro n hn
    rw [hf_step_land n hn, hland _ (hf_bound (n - 3))]
  have hg0 : P12705462691346672858.a 0 = 2 := by
    have h0 : (0 : ℕ) < ([2, 3, 4, 7] : List ℤ).length := by decide
    unfold P12705462691346672858.a
    rw [SequenceMachineLib.rec_of_lt _ _ h0]
    rfl
  have hg1 : P12705462691346672858.a 1 = 3 := by
    have h1 : (1 : ℕ) < ([2, 3, 4, 7] : List ℤ).length := by decide
    unfold P12705462691346672858.a
    rw [SequenceMachineLib.rec_of_lt _ _ h1]
    rfl
  have hg2 : P12705462691346672858.a 2 = 4 := by
    have h2 : (2 : ℕ) < ([2, 3, 4, 7] : List ℤ).length := by decide
    unfold P12705462691346672858.a
    rw [SequenceMachineLib.rec_of_lt _ _ h2]
    rfl
  have hg3 : P12705462691346672858.a 3 = 7 := by
    have h3 : (3 : ℕ) < ([2, 3, 4, 7] : List ℤ).length := by decide
    unfold P12705462691346672858.a
    rw [SequenceMachineLib.rec_of_lt _ _ h3]
    rfl
  have hg_step : ∀ n : ℕ, 4 ≤ n → P12705462691346672858.a n = P12705462691346672858.a (n - 1) + P12705462691346672858.a (n - 3) - P12705462691346672858.a (n - 4) := by
    intro n hn
    have hle : ([2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using hn
    unfold P12705462691346672858.a
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hS_apply : ∀ n : ℕ, P15518491467553829462.a n = ∑ j ∈ Finset.range (n + 1), P15518491467553829462.f1 j := by
    intro n
    unfold P15518491467553829462.a
    simp [SequenceMachineLib.memo_apply]
  have hS_succ : ∀ m : ℕ, P15518491467553829462.a (m + 1) = P15518491467553829462.a m + P15518491467553829462.f1 (m + 1) := by
    intro m
    rw [hS_apply, hS_apply, Finset.sum_range_succ]
  have hs0 : P15518491467553829462.a 0 = 2 := by
    simp [hS_apply, hf0]
  have hs1 : P15518491467553829462.a 1 = 3 := by
    have h := hS_succ 0
    rw [hs0, hf1] at h
    exact h
  have hs2 : P15518491467553829462.a 2 = 4 := by
    have h := hS_succ 1
    rw [hs1, hf2] at h
    exact h
  have hs3 : P15518491467553829462.a 3 = 7 := by
    have h := hS_succ 2
    rw [hs2, hf3] at h
    exact h
  unfold P15518491467553829462.Spec
  intro n
  show ((P15518491467553829462.a n : ℤ) = P12705462691346672858.a n)
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [hs0, hs1, hs2, hs3, hg0, hg1, hg2, hg3]
  · have hn4 : 4 ≤ n := by omega
    have IH1 : ((P15518491467553829462.a (n - 1) : ℤ)) = P12705462691346672858.a (n - 1) := IH (n - 1) (by omega)
    have IH3 : ((P15518491467553829462.a (n - 3) : ℤ)) = P12705462691346672858.a (n - 3) := IH (n - 3) (by omega)
    have IH4 : ((P15518491467553829462.a (n - 4) : ℤ)) = P12705462691346672858.a (n - 4) := IH (n - 4) (by omega)
    have hSnZ : ((P15518491467553829462.a n : ℤ)) = ((P15518491467553829462.a (n - 1) : ℤ)) + ((P15518491467553829462.f1 n : ℤ)) := by
      have hnat : P15518491467553829462.a n = P15518491467553829462.a (n - 1) + P15518491467553829462.f1 n := by
        have h := hS_succ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at h
      exact_mod_cast hnat
    have hS3 : ((P15518491467553829462.a (n - 3) : ℤ)) = ((P15518491467553829462.a (n - 4) : ℤ)) + ((P15518491467553829462.f1 (n - 3) : ℤ)) := by
      have hnat : P15518491467553829462.a (n - 3) = P15518491467553829462.a (n - 4) + P15518491467553829462.f1 (n - 3) := by
        have h := hS_succ (n - 4)
        rwa [show n - 4 + 1 = n - 3 by omega] at h
      exact_mod_cast hnat
    have hfZ : ((P15518491467553829462.f1 n : ℤ)) = ((P15518491467553829462.f1 (n - 3) : ℤ)) := by
      exact_mod_cast hf_step n hn4
    have hF3 : ((P15518491467553829462.f1 (n - 3) : ℤ)) = P12705462691346672858.a (n - 3) - P12705462691346672858.a (n - 4) := by
      linarith [hS3, IH3, IH4]
    have hgstep := hg_step n hn4
    linarith [hSnZ, IH1, hfZ, hF3, hgstep]

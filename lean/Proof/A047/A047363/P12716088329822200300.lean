import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=1, a(5)=2` -/
theorem A047363.P12716088329822200300.correct : A047363.P12716088329822200300.Spec := by
  have hf : ∀ k : ℕ, A047363.P12716088329822200300.f1 k =
      if k = 0 then 0 else if k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 then 1 else 2 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 6
    · interval_cases k <;> simp [A047363.P12716088329822200300.f1,
        SequenceMachineLib.rec_of_lt]
    · have hk6 : 6 ≤ k := by omega
      have hlen : ([0, 2, 1, 1, 1, 2] : List ℕ).length ≤ k := by simpa using hk6
      have h1 : k - 5 < k := by omega
      have h2 : k - 2 < k := by omega
      have hL : A047363.P12716088329822200300.f1 k =
          A047363.P12716088329822200300.f1 (k - 5) ^
            A047363.P12716088329822200300.f1 (k - 2) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 1, 1, 1, 2]
          (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := k) hlen
        simpa [A047363.P12716088329822200300.f1, h1, h2] using h
      rw [hL, IH (k - 5) h1, IH (k - 2) h2]
      have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      have hm5 : (k - 5) % 5 = k % 5 := by omega
      have hm2 : (k - 2) % 5 = (k % 5 + 3) % 5 := by omega
      have nz : k ≠ 0 := by omega
      have nz5 : k - 5 ≠ 0 := by omega
      have nz2 : k - 2 ≠ 0 := by omega
      rcases hr with r | r | r | r | r <;> simp_all
  have hB0 : A047363.P7486090247302327639.a 0 = 0 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047363.P7486090247302327639.a 1 = 2 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hB2 : A047363.P7486090247302327639.a 2 = 3 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hB3 : A047363.P7486090247302327639.a 3 = 4 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hB4 : A047363.P7486090247302327639.a 4 = 5 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hB5 : A047363.P7486090247302327639.a 5 = 7 := by
    simp [A047363.P7486090247302327639.a, SequenceMachineLib.rec_of_lt]
  have hSum : ∀ n : ℕ,
      ((∑ j ∈ Finset.range (n + 1), A047363.P12716088329822200300.f1 j : ℕ) : ℤ) =
        A047363.P7486090247302327639.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 6
    · interval_cases n <;> simp [Finset.sum_range_succ, hf, hB0, hB1, hB2, hB3, hB4, hB5]
    · have hn6 : 6 ≤ n := by omega
      have l1 : n - 1 < n := by omega
      have l5 : n - 5 < n := by omega
      have l6 : n - 6 < n := by omega
      have ih1 := IH (n - 1) l1
      have ih5 := IH (n - 5) l5
      have ih6 := IH (n - 6) l6
      have hBrec : A047363.P7486090247302327639.a n =
          A047363.P7486090247302327639.a (n - 1) +
            A047363.P7486090247302327639.a (n - 5) -
            A047363.P7486090247302327639.a (n - 6) := by
        have hlen : ([0, 2, 3, 4, 5, 7] : List ℤ).length ≤ n := by simpa using hn6
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 3, 4, 5, 7]
          (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := n) hlen
        simpa [A047363.P7486090247302327639.a, l1, l5, l6] using h
      have hfper : A047363.P12716088329822200300.f1 n =
          A047363.P12716088329822200300.f1 (n - 5) := by
        rw [hf n, hf (n - 5)]
        have e5 : (n - 5) % 5 = n % 5 := by omega
        have nz : n ≠ 0 := by omega
        have nz5 : n - 5 ≠ 0 := by omega
        simp [e5, nz, nz5]
      have hS1 : (∑ j ∈ Finset.range (n + 1),
            A047363.P12716088329822200300.f1 j) =
          (∑ j ∈ Finset.range ((n - 1) + 1),
            A047363.P12716088329822200300.f1 j) +
            A047363.P12716088329822200300.f1 n := by
        have e : n + 1 = ((n - 1) + 1) + 1 := by omega
        rw [e, Finset.sum_range_succ, show (n - 1) + 1 = n by omega]
      have hS5 : (∑ j ∈ Finset.range ((n - 5) + 1),
            A047363.P12716088329822200300.f1 j) =
          (∑ j ∈ Finset.range ((n - 6) + 1),
            A047363.P12716088329822200300.f1 j) +
            A047363.P12716088329822200300.f1 (n - 5) := by
        have e : (n - 5) + 1 = ((n - 6) + 1) + 1 := by omega
        rw [e, Finset.sum_range_succ, show (n - 6) + 1 = n - 5 by omega]
      have hS1c : ((∑ j ∈ Finset.range (n + 1),
            A047363.P12716088329822200300.f1 j : ℕ) : ℤ) =
          ((∑ j ∈ Finset.range ((n - 1) + 1),
            A047363.P12716088329822200300.f1 j : ℕ) : ℤ) +
            (A047363.P12716088329822200300.f1 n : ℤ) := by
        exact_mod_cast hS1
      have hS5c : ((∑ j ∈ Finset.range ((n - 5) + 1),
            A047363.P12716088329822200300.f1 j : ℕ) : ℤ) =
          ((∑ j ∈ Finset.range ((n - 6) + 1),
            A047363.P12716088329822200300.f1 j : ℕ) : ℤ) +
            (A047363.P12716088329822200300.f1 (n - 5) : ℤ) := by
        exact_mod_cast hS5
      have hfperc : (A047363.P12716088329822200300.f1 n : ℤ) =
          (A047363.P12716088329822200300.f1 (n - 5) : ℤ) := by
        exact_mod_cast hfper
      linarith [ih1, ih5, ih6, hBrec, hS1c, hS5c, hfperc]
  intro n
  simp only [A047363.P12716088329822200300.a, A047363,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hSum n

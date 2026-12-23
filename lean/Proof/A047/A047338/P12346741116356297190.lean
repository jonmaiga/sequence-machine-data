import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047338.P12346741116356297190.correct : A047338.P12346741116356297190.Spec := by
  intro n
  have hf : ∀ k : ℕ, P12346741116356297190.f1 k = if k % 4 = 0 ∧ k ≠ 0 then 4 else 1 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · have h0 : P12346741116356297190.f1 0 = 1 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
        simpa [P12346741116356297190.f1] using h
      have h1 : P12346741116356297190.f1 1 = 1 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
        simpa [P12346741116356297190.f1] using h
      have h2 : P12346741116356297190.f1 2 = 1 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
        simpa [P12346741116356297190.f1] using h
      have h3 : P12346741116356297190.f1 3 = 1 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
        simpa [P12346741116356297190.f1] using h
      have h4 : P12346741116356297190.f1 4 = 4 := by
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
        simpa [P12346741116356297190.f1] using h
      interval_cases k <;> simp [h0, h1, h2, h3, h4]
    · have hk5 : 5 ≤ k := by omega
      have hlt : k - 4 < k := by omega
      have hlen : ([1, 1, 1, 1, 4] : List ℕ).length ≤ k := hk5
      have hstep : P12346741116356297190.f1 k = P12346741116356297190.f1 (k - 4) := by
        have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4)) (n := k) hlen
        simpa [P12346741116356297190.f1, hlt] using h
      rw [hstep, ih (k - 4) hlt]
      by_cases hmod : k % 4 = 0
      · have hmod2 : (k - 4) % 4 = 0 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk40 : k - 4 ≠ 0 := by omega
        simp [hmod, hmod2, hk0, hk40]
      · have hmod2 : (k - 4) % 4 ≠ 0 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk40 : k - 4 ≠ 0 := by omega
        simp [hmod, hmod2, hk0, hk40]
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P12346741116356297190.f1 j = n + 1 + 3 * (n / 4) := by
    intro n
    induction n with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), P12346741116356297190.f1 j) = k + 1 + 1 + 3 * ((k + 1) / 4)
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hmod : (k + 1) % 4 = 0
      · have hcond : (k + 1) % 4 = 0 ∧ k + 1 ≠ 0 := ⟨hmod, by omega⟩
        rw [if_pos hcond]
        omega
      · have hcond : ¬ ((k + 1) % 4 = 0 ∧ k + 1 ≠ 0) := fun h => hmod h.1
        rw [if_neg hcond]
        omega
  have ha : (P12346741116356297190.a n : ℤ) =
      ((∑ j ∈ Finset.range (n + 1), P12346741116356297190.f1 j : ℕ) : ℤ) := by
    simp only [P12346741116356297190.a, SequenceMachineLib.memo_apply]
  have hb : A047338 (n + 1) = (n : ℤ) + 1 + 3 * ⌊(n : ℚ) / 4⌋ := by
    simp only [A047338, A047338.P6849355561173755493.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hfloor : ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : 4 * (n / 4) ≤ n := by omega
      have h1q : (4 : ℚ) * (((n / 4 : ℕ) : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      linarith
    · have h2 : n < 4 * (n / 4 + 1) := by omega
      have h2q : (n : ℚ) < (4 : ℚ) * ((((n / 4 : ℕ) : ℤ) : ℚ) + 1) := by exact_mod_cast h2
      linarith
  have hsZ : ((∑ j ∈ Finset.range (n + 1), P12346741116356297190.f1 j : ℕ) : ℤ) =
      (n : ℤ) + 1 + 3 * ((n / 4 : ℕ) : ℤ) := by
    exact_mod_cast hs n
  rw [ha, hb, hfloor, hsZ]

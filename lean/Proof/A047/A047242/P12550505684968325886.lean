import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047242.P12550505684968325886.correct : A047242.P12550505684968325886.Spec := by
  have hF0 : P12550505684968325886.f1 0 = 0 := by
    simp [P12550505684968325886.f1, SequenceMachineLib.rec_of_lt]
  have hF1 : P12550505684968325886.f1 1 = 1 := by
    simp [P12550505684968325886.f1, SequenceMachineLib.rec_of_lt]
  have hF2 : P12550505684968325886.f1 2 = 2 := by
    simp [P12550505684968325886.f1, SequenceMachineLib.rec_of_lt]
  have hF3 : P12550505684968325886.f1 3 = 3 := by
    simp [P12550505684968325886.f1, SequenceMachineLib.rec_of_lt]
  have hB0 : A047242.P3888921886104642664.a 0 = 0 := by
    norm_num [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply]
  have hB1 : A047242.P3888921886104642664.a 1 = 1 := by
    norm_num [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply]
  have hB2 : A047242.P3888921886104642664.a 2 = 3 := by
    norm_num [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply]
  have hB3 : A047242.P3888921886104642664.a 3 = 6 := by
    norm_num [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply]
  have hFrec : ∀ n : ℕ, 4 ≤ n →
      P12550505684968325886.f1 n = P12550505684968325886.f1 (n - 3) := by
    intro n hn
    have hlen : ([0, 1, 2, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le (n := n)
      [0, 1, 2, 3] (fun n g => g (n - 3)) hlen
    simpa [P12550505684968325886.f1, hlt] using h
  have hBshift : ∀ n : ℕ,
      A047242.P3888921886104642664.a (n + 3) =
        A047242.P3888921886104642664.a n + 6 := by
    intro n
    have hf1 : ⌊(((n + 3) : ℕ) : ℚ) / 3⌋ = ⌊(n : ℚ) / 3⌋ + 1 := by
      have e : (((n + 3) : ℕ) : ℚ) / 3 = (n : ℚ) / 3 + ((1 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [e, Int.floor_add_intCast]
    have hf2 : ⌊((2 * ((((n + 3 : ℕ) : ℤ)) + 1) : ℤ) - 2 : ℚ) / 3⌋ =
        ⌊((2 * (n + 1) : ℤ) - 2 : ℚ) / 3⌋ + 2 := by
      have e : ((2 * ((((n + 3 : ℕ) : ℤ)) + 1) : ℤ) - 2 : ℚ) / 3 =
          ((2 * (n + 1) : ℤ) - 2 : ℚ) / 3 + ((2 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [e, Int.floor_add_intCast]
    simp only [A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply]
    rw [hf1, hf2]
    push_cast
    ring
  have hBrec : ∀ n : ℕ, 4 ≤ n →
      A047242.P3888921886104642664.a n =
        A047242.P3888921886104642664.a (n - 1) +
        A047242.P3888921886104642664.a (n - 3) -
        A047242.P3888921886104642664.a (n - 4) := by
    intro n hn
    have h1 := hBshift (n - 4)
    have e1 : (n - 4) + 3 = n - 1 := by omega
    rw [e1] at h1
    have h2 := hBshift (n - 3)
    have e2 : (n - 3) + 3 = n := by omega
    rw [e2] at h2
    rw [h2, h1]
    ring
  have hAstep : ∀ n : ℕ, P12550505684968325886.a (n + 1) =
      P12550505684968325886.a n + P12550505684968325886.f1 (n + 1) := by
    intro n
    simp [P12550505684968325886.a, Finset.sum_range_succ]
  have hA0 : P12550505684968325886.a 0 = 0 := by
    simp [P12550505684968325886.a, Finset.sum_range_succ, hF0]
  have hA1 : P12550505684968325886.a 1 = 1 := by
    have h := hAstep 0
    simpa [hA0, hF1] using h
  have hA2 : P12550505684968325886.a 2 = 3 := by
    have h := hAstep 1
    simpa [hA1, hF2] using h
  have hA3 : P12550505684968325886.a 3 = 6 := by
    have h := hAstep 2
    simpa [hA2, hF3] using h
  have key : ∀ n : ℕ, (P12550505684968325886.a n : ℤ) =
      A047242.P3888921886104642664.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        have hstep1nat := hAstep (n - 1)
        have e1 : n - 1 + 1 = n := by omega
        rw [e1] at hstep1nat
        have hstep1 : (P12550505684968325886.a n : ℤ) =
            (P12550505684968325886.a (n - 1) : ℤ) +
            (P12550505684968325886.f1 n : ℤ) := by
          exact_mod_cast hstep1nat
        have hstep3nat := hAstep (n - 4)
        have e3 : n - 4 + 1 = n - 3 := by omega
        rw [e3] at hstep3nat
        have hstep3 : (P12550505684968325886.a (n - 3) : ℤ) =
            (P12550505684968325886.a (n - 4) : ℤ) +
            (P12550505684968325886.f1 (n - 3) : ℤ) := by
          exact_mod_cast hstep3nat
        have hf3 : (P12550505684968325886.f1 (n - 3) : ℤ) =
            (P12550505684968325886.a (n - 3) : ℤ) -
            (P12550505684968325886.a (n - 4) : ℤ) := by
          rw [hstep3]
          ring
        have hf_eq : (P12550505684968325886.f1 n : ℤ) =
            (P12550505684968325886.f1 (n - 3) : ℤ) := by
          exact_mod_cast hFrec n hn4
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hb := hBrec n hn4
        rw [hstep1, hf_eq, hf3, ih1, ih3, ih4, hb]
        ring
  intro n
  simpa [A047242] using key n

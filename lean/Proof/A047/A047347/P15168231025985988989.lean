import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(∑[3*n])/3]` -/
theorem A047347.P15168231025985988989.correct : A047347.P15168231025985988989.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P15168231025985988989.f2 j = 3 * j := by
    intro j
    simp [P15168231025985988989.f2]
  have hper : ∀ k : ℕ, P15168231025985988989.f1 (k + 4) =
      P15168231025985988989.f1 (k + 1) := by
    intro k
    have hS : (∑ j ∈ Finset.range (k + 1 + 1 + 1 + 1 + 1),
          P15168231025985988989.f2 j) =
        (∑ j ∈ Finset.range (k + 1 + 1), P15168231025985988989.f2 j) +
          9 * (k + 3) := by
      simp only [Finset.sum_range_succ, hf2]
      ring
    have hpos : 0 < ∑ j ∈ Finset.range (k + 1 + 1),
        P15168231025985988989.f2 j := by
      rw [Finset.sum_range_succ, hf2 (k + 1)]
      omega
    have hpos4 : 0 < ∑ j ∈ Finset.range (k + 1 + 1 + 1 + 1 + 1),
        P15168231025985988989.f2 j := by
      rw [hS]
      omega
    have hdr : SequenceMachineLib.digitalRoot
          ((∑ j ∈ Finset.range (k + 1 + 1 + 1 + 1 + 1),
            P15168231025985988989.f2 j : ℕ) : ℤ) =
        SequenceMachineLib.digitalRoot
          ((∑ j ∈ Finset.range (k + 1 + 1),
            P15168231025985988989.f2 j : ℕ) : ℤ) := by
      unfold SequenceMachineLib.digitalRoot
      have h1 : ((∑ j ∈ Finset.range (k + 1 + 1),
            P15168231025985988989.f2 j : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      have h4 : ((∑ j ∈ Finset.range (k + 1 + 1 + 1 + 1 + 1),
            P15168231025985988989.f2 j : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast hpos4.ne'
      rw [if_neg h4, if_neg h1]
      simp only [Int.natAbs_natCast, hS]
      omega
    simp only [P15168231025985988989.f1, SequenceMachineLib.memo_apply]
    exact congrArg (fun x : ℕ => (x : ℚ) / 3) hdr
  have hastep : ∀ k : ℕ, P15168231025985988989.a (k + 1) =
      P15168231025985988989.a k + P15168231025985988989.f1 (k + 1) := by
    intro k
    simp only [P15168231025985988989.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hA : ∀ k : ℕ, A047347 (k + 1) =
      A047347.P7840429224213069562.a k := by
    intro k
    simp [A047347]
  have hBstep : ∀ m : ℕ, A047347.P7840429224213069562.a (m + 4) =
      A047347.P7840429224213069562.a (m + 3) +
        A047347.P7840429224213069562.a (m + 1) -
        A047347.P7840429224213069562.a m := by
    intro m
    have hrec := SequenceMachineLib.rec_of_le (α := ℤ)
      ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
      (by show 4 ≤ m + 4; omega)
    show SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 4) =
        SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 3) +
        SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m + 1) -
        SequenceMachineLib.rec ([0, 1, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m
    rw [hrec]
    dsimp only
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega,
      if_pos (show m + 3 < m + 4 by omega),
      if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)]
  have hB0 : A047347.P7840429224213069562.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB1 : A047347.P7840429224213069562.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB2 : A047347.P7840429224213069562.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have hB3 : A047347.P7840429224213069562.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 7]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047347.P7840429224213069562.a] using h
  have ha0 : P15168231025985988989.a 0 = 0 := by
    norm_num [P15168231025985988989.a, P15168231025985988989.f1,
      P15168231025985988989.f2, SequenceMachineLib.digitalRoot,
      Finset.sum_range_succ]
  have ha1 : P15168231025985988989.a 1 = 1 := by
    norm_num [P15168231025985988989.a, P15168231025985988989.f1,
      P15168231025985988989.f2, SequenceMachineLib.digitalRoot,
      Finset.sum_range_succ]
  have ha2 : P15168231025985988989.a 2 = 4 := by
    norm_num [P15168231025985988989.a, P15168231025985988989.f1,
      P15168231025985988989.f2, SequenceMachineLib.digitalRoot,
      Finset.sum_range_succ]
  have ha3 : P15168231025985988989.a 3 = 7 := by
    norm_num [P15168231025985988989.a, P15168231025985988989.f1,
      P15168231025985988989.f2, SequenceMachineLib.digitalRoot,
      Finset.sum_range_succ]
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 4
  · interval_cases n <;>
      simp [hA, hB0, hB1, hB2, hB3, ha0, ha1, ha2, ha3]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have ih3 := ih (m + 3) (by omega)
    have ih1 := ih (m + 1) (by omega)
    have ih0 := ih m (by omega)
    simp only [hA] at ih3 ih1 ih0
    have hBQ : (A047347.P7840429224213069562.a (m + 4) : ℚ) =
        (A047347.P7840429224213069562.a (m + 3) : ℚ) +
          (A047347.P7840429224213069562.a (m + 1) : ℚ) -
          (A047347.P7840429224213069562.a m : ℚ) := by
      rw [hBstep m]
      push_cast
      ring
    have hstep4 : P15168231025985988989.a (m + 4) =
        P15168231025985988989.a (m + 3) + P15168231025985988989.f1 (m + 4) :=
      hastep (m + 3)
    have hstep1 : P15168231025985988989.a (m + 1) =
        P15168231025985988989.a m + P15168231025985988989.f1 (m + 1) :=
      hastep m
    rw [hA (m + 4), hBQ, ← ih3, ← ih1, ← ih0, hstep4, hper m, hstep1]
    ring

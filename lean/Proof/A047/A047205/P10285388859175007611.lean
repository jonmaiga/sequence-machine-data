import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, dr(∑[3*n]))]` -/
theorem A047205.P10285388859175007611.correct : A047205.P10285388859175007611.Spec := by
  intro n
  have hf2 : ∀ k, P10285388859175007611.f2 k = 3 * k := by
    intro k
    simp only [P10285388859175007611.f2, SequenceMachineLib.memo_apply]
  have hSstep : ∀ k,
      (∑ j ∈ Finset.range (k + 1 + 1), P10285388859175007611.f2 j) =
        (∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j) + 3 * (k + 1) := by
    intro k
    rw [Finset.sum_range_succ, hf2 (k + 1)]
  have hSmod : ∀ k,
      (∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j) % 9 =
        if k % 3 = 1 then 3 else 0 := by
    intro k
    induction k with
    | zero =>
      simp [hf2]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), P10285388859175007611.f2 j) % 9 =
          if (k + 1) % 3 = 1 then 3 else 0
      rw [hSstep k]
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk3 with h | h | h
      · rw [if_neg (show ¬ k % 3 = 1 by omega)] at ih
        rw [if_pos (show (k + 1) % 3 = 1 by omega)]
        omega
      · rw [if_pos h] at ih
        rw [if_neg (show ¬ (k + 1) % 3 = 1 by omega)]
        omega
      · rw [if_neg (show ¬ k % 3 = 1 by omega)] at ih
        rw [if_neg (show ¬ (k + 1) % 3 = 1 by omega)]
        omega
  have hf1 : ∀ k, P10285388859175007611.f1 k =
      if k = 0 then 0 else if k % 3 = 1 then 3 else 1 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp [P10285388859175007611.f1, P10285388859175007611.f2,
        SequenceMachineLib.digitalRoot]
    · have hSpos : 0 < ∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j := by
        have hle : P10285388859175007611.f2 1 ≤
            ∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        rw [hf2 1] at hle
        omega
      have hne : (((∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j : ℕ) : ℤ)) ≠ 0 := by
        exact_mod_cast (ne_of_gt hSpos)
      have hmod := hSmod k
      by_cases hk1 : k % 3 = 1
      · have h1 : ((∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j) - 1) % 9 = 2 := by
          rw [if_pos hk1] at hmod
          omega
        have hland : Nat.land 3 (SequenceMachineLib.digitalRoot
            (((∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j : ℕ) : ℤ))) = 3 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne]
          simp only [Int.natAbs_natCast]
          rw [h1]
          decide
        simp only [P10285388859175007611.f1, SequenceMachineLib.memo_apply, hland]
        simp [hk0, hk1]
      · have h1 : ((∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j) - 1) % 9 = 8 := by
          rw [if_neg hk1] at hmod
          omega
        have hland : Nat.land 3 (SequenceMachineLib.digitalRoot
            (((∑ j ∈ Finset.range (k + 1), P10285388859175007611.f2 j : ℕ) : ℤ))) = 1 := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne]
          simp only [Int.natAbs_natCast]
          rw [h1]
          decide
        simp only [P10285388859175007611.f1, SequenceMachineLib.memo_apply, hland]
        simp [hk0, hk1]
  have ha_nat : ∀ m, P10285388859175007611.a m = m + 2 * ((m + 2) / 3) := by
    intro m
    induction m with
    | zero =>
      simp [P10285388859175007611.a, hf1]
    | succ k ih =>
      show P10285388859175007611.a (k + 1) = k + 1 + 2 * ((k + 1 + 2) / 3)
      have hsucc : P10285388859175007611.a (k + 1) =
          P10285388859175007611.a k + P10285388859175007611.f1 (k + 1) := by
        simp only [P10285388859175007611.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsucc, ih, hf1 (k + 1)]
      by_cases hc : (k + 1) % 3 = 1
      · rw [if_neg (show ¬ (k + 1) = 0 by omega), if_pos hc]
        omega
      · rw [if_neg (show ¬ (k + 1) = 0 by omega), if_neg hc]
        omega
  have hb : ∀ m, A047205.P15681585372041631801.a m =
      ((m + 2 * ((m + 2) / 3) : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;>
          simp [A047205.P15681585372041631801.a, SequenceMachineLib.rec_of_lt]
      · have hm4 : 4 ≤ m := by omega
        have hrec : A047205.P15681585372041631801.a m =
            A047205.P15681585372041631801.a (m - 1) +
            A047205.P15681585372041631801.a (m - 3) -
            A047205.P15681585372041631801.a (m - 4) := by
          unfold A047205.P15681585372041631801.a
          rw [SequenceMachineLib.rec_of_le _ _ hm4]
          simp [show m - 1 < m by omega, show m - 3 < m by omega,
            show m - 4 < m by omega]
        rw [hrec, ih (m - 1) (by omega), ih (m - 3) (by omega),
          ih (m - 4) (by omega)]
        omega
  show ((P10285388859175007611.a n : ℕ) : ℤ) = A047205 (n + 1)
  simp only [A047205]
  rw [show n + 1 - 1 = n by omega, hb n, ha_nat n]

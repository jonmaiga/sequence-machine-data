import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-4))²]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047362.P4641423849276111304.correct : A047362.P4641423849276111304.Spec := by
  intro n
  have hf0 : P4641423849276111304.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 0) (by norm_num)
    simpa [P4641423849276111304.f1] using h
  have hf1 : P4641423849276111304.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 1) (by norm_num)
    simpa [P4641423849276111304.f1] using h
  have hf2 : P4641423849276111304.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 2) (by norm_num)
    simpa [P4641423849276111304.f1] using h
  have hf3 : P4641423849276111304.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 3) (by norm_num)
    simpa [P4641423849276111304.f1] using h
  have hf4 : P4641423849276111304.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 4) (by norm_num)
    simpa [P4641423849276111304.f1] using h
  have hf_step : ∀ k, 5 ≤ k →
      P4641423849276111304.f1 k = (2 - P4641423849276111304.f1 (k - 4)) ^ 2 := by
    intro k hk
    have hk4 : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([2, 1, 1, 1, 4] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := k) (by simpa using hk)
    simpa [P4641423849276111304.f1, hk4] using h
  have hf_formula : ∀ k, P4641423849276111304.f1 k =
      if k = 0 then (2 : ℤ) else if k % 4 = 0 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk5 : k < 5
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5' : 5 ≤ k := by omega
        have hstep := hf_step k hk5'
        have hih := ih (k - 4) (by omega)
        rw [hstep, hih]
        by_cases hmod : k % 4 = 0
        · have hk0 : k ≠ 0 := by omega
          have hkm0 : k - 4 ≠ 0 := by omega
          have hkmm : (k - 4) % 4 = 0 := by omega
          simp [hk0, hkm0, hmod, hkmm]
        · have hk0 : k ≠ 0 := by omega
          have hkm0 : k - 4 ≠ 0 := by omega
          have hkmm : (k - 4) % 4 ≠ 0 := by omega
          simp [hk0, hkm0, hmod, hkmm]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    have hcast : (((m / 4 : ℕ) : ℤ) : ℚ) = ((m / 4 : ℕ) : ℚ) := by
      simp only [Int.cast_natCast]
    rw [Int.floor_eq_iff, hcast]
    have h1 : m / 4 * 4 ≤ m := by omega
    have h2 : m < (m / 4 + 1) * 4 := by omega
    have h1q : ((m / 4 : ℕ) : ℚ) * 4 ≤ (m : ℚ) := by
      have h : ((m / 4 * 4 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
      push_cast at h
      linarith
    have h2q : (m : ℚ) < (((m / 4 : ℕ) : ℚ) + 1) * 4 := by
      have h : (m : ℚ) < (((m / 4 + 1) * 4 : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h
      linarith
    constructor <;> linarith
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P4641423849276111304.f1 j =
      (k : ℤ) + 2 + 3 * (((k / 4 : ℕ)) : ℤ) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (k + 1)]
      by_cases hmod : (k + 1) % 4 = 0
      · have hdiv : (k + 1) / 4 = k / 4 + 1 := by omega
        have hk1 : k + 1 ≠ 0 := by omega
        rw [if_neg hk1, if_pos hmod, hdiv]
        push_cast
        ring
      · have hdiv : (k + 1) / 4 = k / 4 := by omega
        have hk1 : k + 1 ≠ 0 := by omega
        rw [if_neg hk1, if_neg hmod, hdiv]
        push_cast
        ring
  simp only [P4641423849276111304.a, A047362,
    A047362.P986576239208204357.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hfloor n]

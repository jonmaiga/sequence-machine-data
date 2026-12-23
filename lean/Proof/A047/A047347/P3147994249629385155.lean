import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(dr(n^3)/3)]` -/
theorem A047347.P3147994249629385155.correct : A047347.P3147994249629385155.Spec := by
  intro n
  have hdig : ∀ j : ℕ, j ≠ 0 → P3147994249629385155.f1 j =
      ⌈(((1 + (j ^ 3 - 1) % 9 : ℕ) : ℚ)) / 3⌉ := by
    intro j hj
    have hne : ((j : ℤ) ^ 3) ≠ 0 := by
      have hjz : (j : ℤ) ≠ 0 := by exact_mod_cast hj
      exact pow_ne_zero 3 hjz
    have hnatAbs : ((j : ℤ) ^ 3).natAbs = j ^ 3 := by
      have hcast : ((j : ℤ) ^ 3) = (((j ^ 3 : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [hcast, Int.natAbs_natCast]
    simp only [P3147994249629385155.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, hnatAbs]
  have hpoint : ∀ j : ℕ, j ≠ 0 → P3147994249629385155.f1 j =
      if j % 3 = 1 then (1 : ℤ) else 3 := by
    intro j hj
    obtain ⟨q, r, hr, hjeq⟩ : ∃ q r : ℕ, r < 3 ∧ j = 3 * q + r := by
      refine ⟨j / 3, j % 3, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    subst hjeq
    rw [hdig _ hj]
    interval_cases r
    · have hq : q ≠ 0 := by omega
      have hqpos : 0 < q := by omega
      have hpos3 : 0 < 3 * q ^ 3 := by positivity
      have hpoly : (3 * q) ^ 3 = 9 * (3 * q ^ 3) := by ring
      have hmod : ((3 * q) ^ 3 - 1) % 9 = 8 := by
        rw [hpoly]
        omega
      have hcond : ¬ ((3 * q) % 3 = 1) := by omega
      simp only [add_zero]
      rw [if_neg hcond, hmod]
      simp only [Int.ceil_eq_iff]
      norm_num
    · have hpoly : (3 * q + 1) ^ 3 = 9 * (3 * q ^ 3 + 3 * q ^ 2 + q) + 1 := by ring
      have hmod : ((3 * q + 1) ^ 3 - 1) % 9 = 0 := by
        rw [hpoly]
        omega
      have hcond : (3 * q + 1) % 3 = 1 := by omega
      rw [if_pos hcond, hmod]
      simp only [Int.ceil_eq_iff]
      norm_num
    · have hpoly : (3 * q + 2) ^ 3 = 9 * (3 * q ^ 3 + 6 * q ^ 2 + 4 * q) + 8 := by ring
      have hmod : ((3 * q + 2) ^ 3 - 1) % 9 = 7 := by
        rw [hpoly]
        omega
      have hcond : ¬ ((3 * q + 2) % 3 = 1) := by omega
      rw [if_neg hcond, hmod]
      simp only [Int.ceil_eq_iff]
      norm_num
  have hf0 : P3147994249629385155.f1 0 = 0 := by
    simp [P3147994249629385155.f1, SequenceMachineLib.digitalRoot]
  have hf1 : P3147994249629385155.f1 1 = 1 := by
    have h := hpoint 1 (by norm_num)
    simpa using h
  have hf2 : P3147994249629385155.f1 2 = 3 := by
    have h := hpoint 2 (by norm_num)
    simpa using h
  have hf3 : P3147994249629385155.f1 3 = 3 := by
    have h := hpoint 3 (by norm_num)
    simpa using h
  have hA0 : P3147994249629385155.a 0 = 0 := by
    simp [P3147994249629385155.a, hf0]
  have hA1 : P3147994249629385155.a 1 = 1 := by
    simp [P3147994249629385155.a, Finset.sum_range_succ, hf0, hf1]
  have hA2 : P3147994249629385155.a 2 = 4 := by
    simp [P3147994249629385155.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have hA3 : P3147994249629385155.a 3 = 7 := by
    simp [P3147994249629385155.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hB0 : A047347.P7840429224213069562.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047347.P7840429224213069562.a] using h
  have hB1 : A047347.P7840429224213069562.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047347.P7840429224213069562.a] using h
  have hB2 : A047347.P7840429224213069562.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047347.P7840429224213069562.a] using h
  have hB3 : A047347.P7840429224213069562.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047347.P7840429224213069562.a] using h
  have hmain : ∀ n : ℕ, P3147994249629385155.a n =
      A047347.P7840429224213069562.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnlt : n < 4
      · interval_cases n
        · rw [hA0, hB0]
        · rw [hA1, hB1]
        · rw [hA2, hB2]
        · rw [hA3, hB3]
      · push_neg at hnlt
        have hBn : A047347.P7840429224213069562.a n =
            A047347.P7840429224213069562.a (n - 1) +
            A047347.P7840429224213069562.a (n - 3) -
            A047347.P7840429224213069562.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hnlt)
          have h1 : n - 1 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          simpa [A047347.P7840429224213069562.a, h1, h3, h4] using h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hAn : P3147994249629385155.a n =
            P3147994249629385155.a (n - 1) + P3147994249629385155.f1 n := by
          simp only [P3147994249629385155.a, SequenceMachineLib.memo_apply]
          rw [show n - 1 + 1 = n by omega, Finset.sum_range_succ]
        have hA3' : P3147994249629385155.a (n - 3) =
            P3147994249629385155.a (n - 4) + P3147994249629385155.f1 (n - 3) := by
          simp only [P3147994249629385155.a, SequenceMachineLib.memo_apply]
          rw [show n - 4 + 1 = n - 3 by omega, Finset.sum_range_succ]
        have hf_eq : P3147994249629385155.f1 n = P3147994249629385155.f1 (n - 3) := by
          rw [hpoint n (by omega), hpoint (n - 3) (by omega)]
          have hmod : (n % 3 = 1) ↔ ((n - 3) % 3 = 1) := by omega
          by_cases h : n % 3 = 1
          · rw [if_pos h, if_pos (hmod.mp h)]
          · rw [if_neg h, if_neg (fun hh => h (hmod.mpr hh))]
        omega
  have htarget : A047347 (n + 1) = A047347.P7840429224213069562.a n := by
    simp [A047347]
  rw [htarget]
  exact hmain n

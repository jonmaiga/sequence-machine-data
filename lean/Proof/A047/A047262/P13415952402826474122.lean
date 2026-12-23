import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, ∑[n])]+n` -/
theorem A047262.P13415952402826474122.correct : A047262.P13415952402826474122.Spec := by
  intro n
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    first | exact Nat.land_one_left x | simp
  have hf1_eq : ∀ j : ℕ, P13415952402826474122.f1 j =
      (∑ i ∈ Finset.range (j + 1), i) % 2 := by
    intro j
    simp only [P13415952402826474122.f1, P13415952402826474122.f2,
      SequenceMachineLib.memo_apply, hland]
  have hf1_0 : P13415952402826474122.f1 0 = 0 := by
    simp [hf1_eq, Finset.sum_range_succ]
  have hf1_1 : P13415952402826474122.f1 1 = 1 := by
    simp [hf1_eq, Finset.sum_range_succ]
  have hf1_2 : P13415952402826474122.f1 2 = 1 := by
    simp [hf1_eq, Finset.sum_range_succ]
  have hf1_3 : P13415952402826474122.f1 3 = 0 := by
    simp [hf1_eq, Finset.sum_range_succ]
  have hf1_4 : P13415952402826474122.f1 4 = 0 := by
    simp [hf1_eq, Finset.sum_range_succ]
  have hf1per : ∀ j : ℕ, P13415952402826474122.f1 (j + 4) =
      P13415952402826474122.f1 j := by
    intro j
    have hS : (∑ i ∈ Finset.range (j + 4 + 1), i) =
        (∑ i ∈ Finset.range (j + 1), i) + (4 * j + 10) := by
      simp only [Finset.sum_range_succ]
      ring
    rw [hf1_eq (j + 4), hf1_eq j, hS]
    omega
  have hf1block : ∀ j : ℕ, P13415952402826474122.f1 (j + 1) +
      P13415952402826474122.f1 (j + 2) + P13415952402826474122.f1 (j + 3) +
      P13415952402826474122.f1 (j + 4) = 2 := by
    intro j
    induction j with
    | zero =>
      show P13415952402826474122.f1 1 + P13415952402826474122.f1 2 +
        P13415952402826474122.f1 3 + P13415952402826474122.f1 4 = 2
      rw [hf1_1, hf1_2, hf1_3, hf1_4]
    | succ k ih =>
      have hper : P13415952402826474122.f1 (k + 5) =
          P13415952402826474122.f1 (k + 1) := hf1per (k + 1)
      show P13415952402826474122.f1 (k + 2) + P13415952402826474122.f1 (k + 3) +
        P13415952402826474122.f1 (k + 4) + P13415952402826474122.f1 (k + 5) = 2
      rw [hper]
      omega
  have ha_step : ∀ j : ℕ, P13415952402826474122.a (j + 4) =
      P13415952402826474122.a j + 6 := by
    intro j
    have hsum : (∑ i ∈ Finset.range (j + 4 + 1), P13415952402826474122.f1 i) =
        (∑ i ∈ Finset.range (j + 1), P13415952402826474122.f1 i) +
        (P13415952402826474122.f1 (j + 1) + P13415952402826474122.f1 (j + 2) +
        P13415952402826474122.f1 (j + 3) + P13415952402826474122.f1 (j + 4)) := by
      simp only [Finset.sum_range_succ]
      ring
    have hB := hf1block j
    have ha4 : P13415952402826474122.a (j + 4) =
        (∑ i ∈ Finset.range (j + 4 + 1), P13415952402826474122.f1 i) + (j + 4) := by
      simp only [P13415952402826474122.a, SequenceMachineLib.memo_apply]
    have haj : P13415952402826474122.a j =
        (∑ i ∈ Finset.range (j + 1), P13415952402826474122.f1 i) + j := by
      simp only [P13415952402826474122.a, SequenceMachineLib.memo_apply]
    rw [ha4, haj, hsum]
    omega
  have hoa_0 : P13415952402826474122.a 0 = 0 := by
    simp [P13415952402826474122.a, hf1_0, Finset.sum_range_succ]
  have hoa_1 : P13415952402826474122.a 1 = 2 := by
    simp [P13415952402826474122.a, hf1_0, hf1_1, Finset.sum_range_succ]
  have hoa_2 : P13415952402826474122.a 2 = 4 := by
    simp [P13415952402826474122.a, hf1_0, hf1_1, hf1_2, Finset.sum_range_succ]
  have hoa_3 : P13415952402826474122.a 3 = 5 := by
    simp [P13415952402826474122.a, hf1_0, hf1_1, hf1_2, hf1_3, Finset.sum_range_succ]
  have hb_0 : P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb_1 : P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb_2 : P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb_3 : P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P17301446676815896594.a] using h
  have hb_step : ∀ j : ℕ, P17301446676815896594.a (j + 4) =
      P17301446676815896594.a j + 6 := by
    intro j
    have hle : ([0, 2, 4, 5] : List ℕ).length ≤ j + 4 := by
      show 4 ≤ j + 4
      omega
    have hsub : j + 4 - 4 = j := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6 : ℕ → (ℕ → ℕ) → ℕ) hle
    simp only [P17301446676815896594.a]
    rw [h]
    simp only [hsub]
    rw [if_pos (by omega)]
  have key : ∀ m : ℕ, P13415952402826474122.a m =
      P17301446676815896594.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hoa_0, hb_0]
        · rw [hoa_1, hb_1]
        · rw [hoa_2, hb_2]
        · rw [hoa_3, hb_3]
      · have ih' := ih (m - 4) (by omega)
        have hstepa := ha_step (m - 4)
        have hstepb := hb_step (m - 4)
        have hnm : m - 4 + 4 = m := by omega
        rw [hnm] at hstepa hstepb
        omega
  have hA : A047262 (n + 1) = (P17301446676815896594.a n : ℤ) := by
    simp [A047262]
  rw [hA, key n]

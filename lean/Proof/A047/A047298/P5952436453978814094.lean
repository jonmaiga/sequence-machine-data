import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[3/a(n-1)])` with `a(0)=1, a(1)=2` -/
theorem A047298.P5952436453978814094.correct : A047298.P5952436453978814094.Spec := by
  intro n
  have hf0 : A047298.P5952436453978814094.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℚ), (2 : ℚ)]
      (fun n f1 => 3 / f1 (n - 1)) (n := 0) (by norm_num)
    simpa [A047298.P5952436453978814094.f1] using h
  have hf1 : A047298.P5952436453978814094.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℚ), (2 : ℚ)]
      (fun n f1 => 3 / f1 (n - 1)) (n := 1) (by norm_num)
    simpa [A047298.P5952436453978814094.f1] using h
  have hf_step : ∀ k, A047298.P5952436453978814094.f1 (k + 2) =
      3 / A047298.P5952436453978814094.f1 (k + 1) := by
    intro k
    have h := SequenceMachineLib.rec_of_le [(1 : ℚ), (2 : ℚ)]
      (fun n f1 => 3 / f1 (n - 1)) (n := k + 2) (by
        simp only [List.length_cons, List.length_nil]
        omega)
    simpa [A047298.P5952436453978814094.f1] using h
  have hf2val : A047298.P5952436453978814094.f1 2 = 3 / 2 := by
    have h := hf_step 0
    simp only [Nat.zero_add] at h
    rw [h, hf1]
  have key : ∀ m : ℕ,
      A047298.P5952436453978814094.f1 (2 * m + 1) = 2 ∧
      A047298.P5952436453978814094.f1 (2 * m + 2) = 3 / 2 ∧
      (∑ j ∈ Finset.range (2 * m + 1), A047298.P5952436453978814094.f1 j) =
        1 + 7 * (m : ℚ) / 2 ∧
      (∑ j ∈ Finset.range (2 * m + 2), A047298.P5952436453978814094.f1 j) =
        3 + 7 * (m : ℚ) / 2 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        norm_num [Finset.sum_range_succ, hf0, hf1, hf2val]
    | succ m ih =>
      obtain ⟨ih1, ih2, ihS1, ihS2⟩ := ih
      have h3 : A047298.P5952436453978814094.f1 (2 * m + 3) = 2 := by
        have h := hf_step (2 * m + 1)
        rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring,
          show 2 * m + 1 + 1 = 2 * m + 2 by ring, ih2] at h
        rw [h]
        norm_num
      have h4 : A047298.P5952436453978814094.f1 (2 * m + 4) = 3 / 2 := by
        have h := hf_step (2 * m + 2)
        rw [show 2 * m + 2 + 2 = 2 * m + 4 by ring,
          show 2 * m + 2 + 1 = 2 * m + 3 by ring, h3] at h
        rw [h]
      have hS3 : (∑ j ∈ Finset.range (2 * m + 3),
          A047298.P5952436453978814094.f1 j) =
          1 + 7 * ((m + 1 : ℕ) : ℚ) / 2 := by
        rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring,
          Finset.sum_range_succ, ihS2, ih2]
        push_cast
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
        exact h3
      · rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring]
        exact h4
      · rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring,
          Finset.sum_range_succ, ihS2, ih2]
        push_cast
        ring
      · rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by ring,
          Finset.sum_range_succ, hS3, h3]
        push_cast
        ring
  have hEven : ∀ m : ℕ,
      ⌈(⌈(7 * ((2 * m : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ =
        ⌊1 + 7 * (m : ℚ) / 2⌋ := by
    intro m
    have hInner : ⌈(7 * ((2 * m : ℕ) : ℚ) + 2) / 2⌉ = 7 * (m : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hz1 : 2 * ((7 * (m : ℤ) + 2) / 2) ≤ 7 * (m : ℤ) + 2 := by omega
    have hz2 : 7 * (m : ℤ) + 2 < 2 * ((7 * (m : ℤ) + 2) / 2) + 2 := by omega
    have hz3 : 7 * (m : ℤ) + 1 ≤ 2 * ((7 * (m : ℤ) + 2) / 2) := by omega
    have hz1q : (2 : ℚ) * (((7 * (m : ℤ) + 2) / 2 : ℤ) : ℚ) ≤
        7 * (m : ℚ) + 2 := by exact_mod_cast hz1
    have hz2q : 7 * (m : ℚ) + 2 <
        (2 : ℚ) * (((7 * (m : ℤ) + 2) / 2 : ℤ) : ℚ) + 2 := by
      exact_mod_cast hz2
    have hz3q : 7 * (m : ℚ) + 1 ≤
        (2 : ℚ) * (((7 * (m : ℤ) + 2) / 2 : ℤ) : ℚ) := by
      exact_mod_cast hz3
    rw [hInner]
    trans ((7 * (m : ℤ) + 2) / 2)
    · rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    · symm
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
  have hOdd : ∀ m : ℕ,
      ⌈(⌈(7 * ((2 * m + 1 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌉ =
        ⌊3 + 7 * (m : ℚ) / 2⌋ := by
    intro m
    have hInner : ⌈(7 * ((2 * m + 1 : ℕ) : ℚ) + 2) / 2⌉ =
        7 * (m : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    have hz1 : 2 * ((7 * (m : ℤ) + 6) / 2) ≤ 7 * (m : ℤ) + 6 := by omega
    have hz2 : 7 * (m : ℤ) + 6 < 2 * ((7 * (m : ℤ) + 6) / 2) + 2 := by omega
    have hz3 : 7 * (m : ℤ) + 5 ≤ 2 * ((7 * (m : ℤ) + 6) / 2) := by omega
    have hz1q : (2 : ℚ) * (((7 * (m : ℤ) + 6) / 2 : ℤ) : ℚ) ≤
        7 * (m : ℚ) + 6 := by exact_mod_cast hz1
    have hz2q : 7 * (m : ℚ) + 6 <
        (2 : ℚ) * (((7 * (m : ℤ) + 6) / 2 : ℤ) : ℚ) + 2 := by
      exact_mod_cast hz2
    have hz3q : 7 * (m : ℚ) + 5 ≤
        (2 : ℚ) * (((7 * (m : ℤ) + 6) / 2 : ℤ) : ℚ) := by
      exact_mod_cast hz3
    rw [hInner]
    trans ((7 * (m : ℤ) + 6) / 2)
    · rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    · symm
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := by
    refine ⟨n / 2, ?_⟩
    omega
  rcases hm with rfl | rfl
  · simp only [A047298.P5952436453978814094.a, A047298,
      A047298.P550719812268701662.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [(key m).2.2.1]
    exact (hEven m).symm
  · simp only [A047298.P5952436453978814094.a, A047298,
      A047298.P550719812268701662.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, (key m).2.2.2]
    exact (hOdd m).symm

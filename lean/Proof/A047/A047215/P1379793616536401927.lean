import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[ogf((2x+3x^2)/(1+x))]]` -/
theorem A047215.P1379793616536401927.correct : A047215.P1379793616536401927.Spec := by
  have hf2_eq : ∀ m : ℕ, P1379793616536401927.f2 m =
      SequenceMachineLib.ogf [0, 2, 3] [1, 1] m := by
    intro m
    simp [P1379793616536401927.f2]
  have hf1_eq : ∀ m : ℕ, P1379793616536401927.f1 m =
      ∑ j ∈ Finset.range (m + 1), P1379793616536401927.f2 j := by
    intro m
    simp [P1379793616536401927.f1]
  have ha_eq : ∀ m : ℕ, P1379793616536401927.a m =
      ∑ j ∈ Finset.range (m + 1), P1379793616536401927.f1 j := by
    intro m
    simp [P1379793616536401927.a]
  have hf1_succ : ∀ m : ℕ, P1379793616536401927.f1 (m + 1) =
      P1379793616536401927.f1 m + P1379793616536401927.f2 (m + 1) := by
    intro m
    rw [hf1_eq (m + 1), hf1_eq m, Finset.sum_range_succ]
  have ha_succ : ∀ m : ℕ, P1379793616536401927.a (m + 1) =
      P1379793616536401927.a m + P1379793616536401927.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), ha_eq m, Finset.sum_range_succ]
  have hnum0 : ([0, 2, 3] : List ℤ).getD 0 0 = 0 := rfl
  have hnum1 : ([0, 2, 3] : List ℤ).getD 1 0 = 2 := rfl
  have hnum2 : ([0, 2, 3] : List ℤ).getD 2 0 = 3 := rfl
  have hden1 : ([1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hden2 : ([1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hdenlen : ([1, 1] : List ℤ).length = 2 := rfl
  have hogf0 : SequenceMachineLib.ogf [0, 2, 3] [1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hnum0
  have hogf1 : SequenceMachineLib.ogf [0, 2, 3] [1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnum1, hden1, hogf0]
  have hogf2 : SequenceMachineLib.ogf [0, 2, 3] [1, 1] 2 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnum2, hden1, hden2, hogf0, hogf1]
  have hf2_0 : P1379793616536401927.f2 0 = 0 := by
    rw [hf2_eq 0]
    exact hogf0
  have hf2_1 : P1379793616536401927.f2 1 = 2 := by
    rw [hf2_eq 1]
    exact hogf1
  have hf2_2 : P1379793616536401927.f2 2 = 1 := by
    rw [hf2_eq 2]
    exact hogf2
  have hlag : ∀ m : ℕ, 3 ≤ m →
      P1379793616536401927.f2 m = - P1379793616536401927.f2 (m - 1) := by
    intro m hm
    rw [hf2_eq m, hf2_eq (m - 1)]
    have h := SequenceMachineLib.ogf_eq_lags ([0, 2, 3] : List ℤ)
      ([1, 1] : List ℤ) m (by simp; omega) (by simp; omega)
    rw [h]
    norm_num [Finset.sum_range_succ, hdenlen, hden1] <;> ring
  have hf2_3 : P1379793616536401927.f2 3 = -1 := by
    have h := hlag 3 (by omega)
    simpa [hf2_2] using h
  have hf1_0 : P1379793616536401927.f1 0 = 0 := by
    rw [hf1_eq 0]
    norm_num [Finset.sum_range_succ, hf2_0]
  have hf1_1 : P1379793616536401927.f1 1 = 2 := by
    have h := hf1_succ 0
    simpa [hf1_0, hf2_1] using h
  have hf1_2 : P1379793616536401927.f1 2 = 3 := by
    have h := hf1_succ 1
    simpa [hf1_1, hf2_2] using h
  have hf1_3 : P1379793616536401927.f1 3 = 2 := by
    have h := hf1_succ 2
    simpa [hf1_2, hf2_3] using h
  have ha_0 : P1379793616536401927.a 0 = 0 := by
    rw [ha_eq 0]
    norm_num [Finset.sum_range_succ, hf1_0]
  have ha_1 : P1379793616536401927.a 1 = 2 := by
    have h := ha_succ 0
    simpa [ha_0, hf1_1] using h
  have hf2_pair : ∀ k : ℕ, P1379793616536401927.f2 (2 * k + 2) = 1 ∧
      P1379793616536401927.f2 (2 * k + 3) = -1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using hf2_2, by simpa using hf2_3⟩
    | succ k ih =>
      show P1379793616536401927.f2 (2 * (k + 1) + 2) = 1 ∧
        P1379793616536401927.f2 (2 * (k + 1) + 3) = -1
      have h1 := hlag (2 * (k + 1) + 2) (by omega)
      rw [show 2 * (k + 1) + 2 - 1 = 2 * k + 3 by omega, ih.2] at h1
      have h2 := hlag (2 * (k + 1) + 3) (by omega)
      rw [show 2 * (k + 1) + 3 - 1 = 2 * (k + 1) + 2 by omega, h1] at h2
      constructor
      · rw [h1]
        norm_num
      · rw [h2]
        norm_num
  have hf1_pair : ∀ k : ℕ, P1379793616536401927.f1 (2 * k + 2) = 3 ∧
      P1379793616536401927.f1 (2 * k + 3) = 2 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using hf1_2, by simpa using hf1_3⟩
    | succ k ih =>
      show P1379793616536401927.f1 (2 * (k + 1) + 2) = 3 ∧
        P1379793616536401927.f1 (2 * (k + 1) + 3) = 2
      have hf2v1 : P1379793616536401927.f2 (2 * (k + 1) + 2) = 1 :=
        (hf2_pair (k + 1)).1
      have hf2v2 : P1379793616536401927.f2 (2 * (k + 1) + 3) = -1 :=
        (hf2_pair (k + 1)).2
      have h_a : P1379793616536401927.f1 (2 * (k + 1) + 2) = 3 := by
        have hsucc := hf1_succ (2 * k + 3)
        rw [show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by omega, ih.2, hf2v1] at hsucc
        rw [hsucc]
        norm_num
      have h_b : P1379793616536401927.f1 (2 * (k + 1) + 3) = 2 := by
        have hsucc := hf1_succ (2 * (k + 1) + 2)
        rw [show 2 * (k + 1) + 2 + 1 = 2 * (k + 1) + 3 by omega, h_a, hf2v2] at hsucc
        rw [hsucc]
        norm_num
      exact ⟨h_a, h_b⟩
  have ha_pair : ∀ k : ℕ, P1379793616536401927.a (2 * k) = 5 * (k : ℤ) ∧
      P1379793616536401927.a (2 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using ha_0, by simpa using ha_1⟩
    | succ k ih =>
      show P1379793616536401927.a (2 * (k + 1)) = 5 * ((k + 1 : ℕ) : ℤ) ∧
        P1379793616536401927.a (2 * (k + 1) + 1) = 5 * ((k + 1 : ℕ) : ℤ) + 2
      have hf1v1 : P1379793616536401927.f1 (2 * (k + 1)) = 3 := by
        have htmp := (hf1_pair k).1
        rwa [show 2 * k + 2 = 2 * (k + 1) by omega] at htmp
      have hf1v2 : P1379793616536401927.f1 (2 * (k + 1) + 1) = 2 := by
        have htmp := (hf1_pair k).2
        rwa [show 2 * k + 3 = 2 * (k + 1) + 1 by omega] at htmp
      have h_a : P1379793616536401927.a (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) := by
        have hsucc := ha_succ (2 * k + 1)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ih.2, hf1v1] at hsucc
        rw [hsucc]
        push_cast
        ring
      have h_b : P1379793616536401927.a (2 * (k + 1) + 1) =
          5 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have hsucc := ha_succ (2 * (k + 1))
        rw [h_a, hf1v2] at hsucc
        rw [hsucc]
      exact ⟨h_a, h_b⟩
  intro n
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
  · subst hk
    rw [show k + k = 2 * k by omega, (ha_pair k).1]
    show 5 * (k : ℤ) = ⌊(5 * ((2 * k : ℕ) : ℚ)) / 2⌋
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · subst hk
    rw [(ha_pair k).2]
    show 5 * (k : ℤ) + 2 = ⌊(5 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌋
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

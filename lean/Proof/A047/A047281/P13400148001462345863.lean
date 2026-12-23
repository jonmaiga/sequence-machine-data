import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3` -/
theorem A047281.P13400148001462345863.correct : A047281.P13400148001462345863.Spec := by
  intro n
  have hf0 : P13400148001462345863.f1 0 = 0 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 0) (by decide)
  have hf1 : P13400148001462345863.f1 1 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 1) (by decide)
  have hf2 : P13400148001462345863.f1 2 = 3 :=
    SequenceMachineLib.rec_of_lt ([0, 3, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 2) (by decide)
  have hfstep : ∀ m : ℕ, 3 ≤ m →
      P13400148001462345863.f1 m = Nat.lor 1 (P13400148001462345863.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 3, 3] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := m) (by simpa using hm)
    simp only [P13400148001462345863.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hf : ∀ m : ℕ, P13400148001462345863.f1 m =
      if m = 0 then 0 else if m % 3 = 0 then 1 else 3 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 3
    · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
      · simp [hf0]
      · simp [hf1]
      · simp [hf2]
    · have hm3 : 3 ≤ m := by omega
      rw [hfstep m hm3, ih (m - 3) (by omega)]
      by_cases hzero : m - 3 = 0
      · have hne : m ≠ 0 := by omega
        have hmod : m % 3 = 0 := by omega
        rw [if_pos hzero, if_neg hne, if_pos hmod]
        decide
      · by_cases hmod3 : (m - 3) % 3 = 0
        · have hne : m ≠ 0 := by omega
          have hmod : m % 3 = 0 := by omega
          rw [if_neg hzero, if_pos hmod3, if_neg hne, if_pos hmod]
          decide
        · have hne : m ≠ 0 := by omega
          have hmod : m % 3 ≠ 0 := by omega
          rw [if_neg hzero, if_neg hmod3, if_neg hne, if_neg hmod]
          decide
  have hfA : ∀ k : ℕ, P13400148001462345863.f1 (3 * k + 1) = 3 := by
    intro k
    have h1 : ¬ (3 * k + 1 = 0) := by omega
    have h2 : ¬ ((3 * k + 1) % 3 = 0) := by omega
    rw [hf, if_neg h1, if_neg h2]
  have hfB : ∀ k : ℕ, P13400148001462345863.f1 (3 * k + 2) = 3 := by
    intro k
    have h1 : ¬ (3 * k + 2 = 0) := by omega
    have h2 : ¬ ((3 * k + 2) % 3 = 0) := by omega
    rw [hf, if_neg h1, if_neg h2]
  have hfC : ∀ k : ℕ, P13400148001462345863.f1 (3 * k + 3) = 1 := by
    intro k
    have h1 : ¬ (3 * k + 3 = 0) := by omega
    have h2 : (3 * k + 3) % 3 = 0 := by omega
    rw [hf, if_neg h1, if_pos h2]
  have hsum0 : ∀ k : ℕ,
      ∑ j ∈ Finset.range (3 * k + 1), P13400148001462345863.f1 j = 7 * k := by
    intro k
    induction k with
    | zero =>
        simp [hf0]
    | succ k ih =>
        rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          show 3 * k + 1 + 1 + 1 = 3 * k + 3 by ring,
          show 3 * k + 1 + 1 = 3 * k + 2 by ring, hfA k, hfB k, hfC k]
        ring
  have hsum1 : ∀ k : ℕ,
      ∑ j ∈ Finset.range (3 * k + 1 + 1), P13400148001462345863.f1 j = 7 * k + 3 := by
    intro k
    rw [Finset.sum_range_succ, hsum0 k, hfA k]
  have hsum2 : ∀ k : ℕ,
      ∑ j ∈ Finset.range (3 * k + 2 + 1), P13400148001462345863.f1 j = 7 * k + 6 := by
    intro k
    rw [show 3 * k + 2 + 1 = 3 * k + 1 + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, hsum0 k,
      show 3 * k + 1 + 1 = 3 * k + 2 by ring, hfA k, hfB k]
  have hfloor0 : ∀ k : ℕ, ⌊(((3 * k : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor1 : ∀ k : ℕ, ⌊(((3 * k + 1 : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor2 : ∀ k : ℕ, ⌊(((3 * k + 2 : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    simp only [P13400148001462345863.a, SequenceMachineLib.memo_apply,
      A047281, Nat.add_sub_cancel, P516580499956932432.a]
    rw [hsum0 k, hfloor0 k]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    simp only [P13400148001462345863.a, SequenceMachineLib.memo_apply,
      A047281, Nat.add_sub_cancel, P516580499956932432.a]
    rw [hsum1 k, hfloor1 k]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    simp only [P13400148001462345863.a, SequenceMachineLib.memo_apply,
      A047281, Nat.add_sub_cancel, P516580499956932432.a]
    rw [hsum2 k, hfloor2 k]
    push_cast
    ring

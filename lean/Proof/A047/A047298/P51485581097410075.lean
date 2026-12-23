import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2, a(4)=2` -/
theorem A047298.P51485581097410075.correct : A047298.P51485581097410075.Spec := by
  have h0 : P51485581097410075.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 0) (by simp)
    simp at h
    exact h
  have h1 : P51485581097410075.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 1) (by simp)
    simp at h
    exact h
  have h2 : P51485581097410075.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 2) (by simp)
    simp at h
    exact h
  have h3 : P51485581097410075.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 3) (by simp)
    simp at h
    exact h
  have h4 : P51485581097410075.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 4) (by simp)
    simp at h
    exact h
  have hshift : ∀ m, 1 ≤ m →
      P51485581097410075.f1 (m + 4) = Nat.factorial (P51485581097410075.f1 m) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 2, 1, 2, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := m + 4)
      (by simp only [List.length_cons, List.length_nil]; omega)
    simp at h
    exact h
  have hf4 : ∀ k, P51485581097410075.f1 (4 * k) = (if k = 0 then 1 else 2) ∧
      P51485581097410075.f1 (4 * k + 1) = 2 ∧
      P51485581097410075.f1 (4 * k + 2) = 1 ∧
      P51485581097410075.f1 (4 * k + 3) = 2 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, h3]
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
        refine ⟨?_, ?_, ?_, ?_⟩
        · have e : 4 * (k + 1) = 4 * k + 4 := by ring
          rw [e, if_neg (by omega : k + 1 ≠ 0)]
          by_cases hk : k = 0
          · subst hk
            simp [h4]
          · have hm : 1 ≤ 4 * k := by omega
            rw [hshift (4 * k) hm, ih0, if_neg hk]
            decide
        · have e : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by ring
          rw [e, hshift (4 * k + 1) (by omega), ih1]
          decide
        · have e : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by ring
          rw [e, hshift (4 * k + 2) (by omega), ih2]
          decide
        · have e : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by ring
          rw [e, hshift (4 * k + 3) (by omega), ih3]
          decide
  have hsum4 : ∀ k, (∑ j ∈ Finset.range (4 * k + 1), P51485581097410075.f1 j) = 7 * k + 1 ∧
      (∑ j ∈ Finset.range (4 * k + 2), P51485581097410075.f1 j) = 7 * k + 3 ∧
      (∑ j ∈ Finset.range (4 * k + 3), P51485581097410075.f1 j) = 7 * k + 4 ∧
      (∑ j ∈ Finset.range (4 * k + 4), P51485581097410075.f1 j) = 7 * k + 6 := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          norm_num [Finset.sum_range_succ, h0, h1, h2, h3]
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
        obtain ⟨a0, a1, a2, a3⟩ := hf4 k
        obtain ⟨b0, b1, b2, b3⟩ := hf4 (k + 1)
        rw [if_neg (by omega : k + 1 ≠ 0)] at b0
        have v4 : P51485581097410075.f1 (4 * k + 4) = 2 := by
          have e : 4 * k + 4 = 4 * (k + 1) := by ring
          rw [e]
          exact b0
        have v5 : P51485581097410075.f1 (4 * k + 5) = 2 := by
          have e : 4 * k + 5 = 4 * (k + 1) + 1 := by ring
          rw [e]
          exact b1
        have v6 : P51485581097410075.f1 (4 * k + 6) = 1 := by
          have e : 4 * k + 6 = 4 * (k + 1) + 2 := by ring
          rw [e]
          exact b2
        have v7 : P51485581097410075.f1 (4 * k + 7) = 2 := by
          have e : 4 * k + 7 = 4 * (k + 1) + 3 := by ring
          rw [e]
          exact b3
        refine ⟨?_, ?_, ?_, ?_⟩
        · have e : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by ring
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih0,
            show (4 * k + 1) + 1 = 4 * k + 2 by ring,
            show (4 * k + 1) + 2 = 4 * k + 3 by ring,
            show (4 * k + 1) + 3 = 4 * k + 4 by ring, a1, a2, a3, v4]
          ring
        · have e : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by ring
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih1,
            show (4 * k + 2) + 1 = 4 * k + 3 by ring,
            show (4 * k + 2) + 2 = 4 * k + 4 by ring,
            show (4 * k + 2) + 3 = 4 * k + 5 by ring, a2, a3, v4, v5]
          ring
        · have e : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by ring
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih2,
            show (4 * k + 3) + 1 = 4 * k + 4 by ring,
            show (4 * k + 3) + 2 = 4 * k + 5 by ring,
            show (4 * k + 3) + 3 = 4 * k + 6 by ring, a3, v4, v5, v6]
          ring
        · have e : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by ring
          rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih3,
            show (4 * k + 4) + 1 = 4 * k + 5 by ring,
            show (4 * k + 4) + 2 = 4 * k + 6 by ring,
            show (4 * k + 4) + 3 = 4 * k + 7 by ring, v4, v5, v6, v7]
          ring
  have hceil0 : ∀ k, ⌈((7 * ((4 * k : ℕ) : ℚ) + 2) / 2)⌉ = 14 * (k : ℤ) + 1 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil1 : ∀ k, ⌈((7 * ((4 * k + 1 : ℕ) : ℚ) + 2) / 2)⌉ = 14 * (k : ℤ) + 5 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil2 : ∀ k, ⌈((7 * ((4 * k + 2 : ℕ) : ℚ) + 2) / 2)⌉ = 14 * (k : ℤ) + 8 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil3 : ∀ k, ⌈((7 * ((4 * k + 3 : ℕ) : ℚ) + 2) / 2)⌉ = 14 * (k : ℤ) + 12 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · obtain ⟨s0, s1, s2, s3⟩ := hsum4 k
    simp only [add_zero]
    simp only [P51485581097410075.a, SequenceMachineLib.memo_apply, A047298,
      A047298.P550719812268701662.a, Nat.add_sub_cancel]
    rw [s0, hceil0 k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · obtain ⟨s0, s1, s2, s3⟩ := hsum4 k
    simp only [P51485581097410075.a, SequenceMachineLib.memo_apply, A047298,
      A047298.P550719812268701662.a, Nat.add_sub_cancel]
    simp only [show (4 * k + 1) + 1 = 4 * k + 2 by ring]
    rw [s1, hceil1 k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · obtain ⟨s0, s1, s2, s3⟩ := hsum4 k
    simp only [P51485581097410075.a, SequenceMachineLib.memo_apply, A047298,
      A047298.P550719812268701662.a, Nat.add_sub_cancel]
    simp only [show (4 * k + 2) + 1 = 4 * k + 3 by ring]
    rw [s2, hceil2 k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · obtain ⟨s0, s1, s2, s3⟩ := hsum4 k
    simp only [P51485581097410075.a, SequenceMachineLib.memo_apply, A047298,
      A047298.P550719812268701662.a, Nat.add_sub_cancel]
    simp only [show (4 * k + 3) + 1 = 4 * k + 4 by ring]
    rw [s3, hceil3 k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2+gcd(2, n)]-3` -/
theorem A047346.P14926036138916212508.correct : A047346.P14926036138916212508.Spec := by
  have hgcd_even : ∀ k : ℕ, Nat.gcd 2 (2 * k) = 2 := by
    intro k
    rw [Nat.gcd_rec, show (2 * k) % 2 = 0 by omega]
    exact Nat.gcd_zero_left 2
  have hgcd_odd : ∀ k : ℕ, Nat.gcd 2 (2 * k + 1) = 1 := by
    intro k
    rw [Nat.gcd_rec, show (2 * k + 1) % 2 = 1 by omega]
    exact Nat.gcd_one_left 2
  have hf_even : ∀ k : ℕ, P14926036138916212508.f1 (2 * k) = 4 := by
    intro k
    simp [P14926036138916212508.f1, hgcd_even k]
  have hf_odd : ∀ k : ℕ, P14926036138916212508.f1 (2 * k + 1) = 3 := by
    intro k
    simp [P14926036138916212508.f1, hgcd_odd k]
  have key : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k + 1), P14926036138916212508.f1 j) = 7 * k + 4 ∧
      (∑ j ∈ Finset.range (2 * k + 1 + 1), P14926036138916212508.f1 j) = 7 * k + 7 := by
    intro k
    induction k with
    | zero =>
      have h0 : P14926036138916212508.f1 0 = 4 := by simpa using hf_even 0
      have h1 : P14926036138916212508.f1 1 = 3 := by simpa using hf_odd 0
      constructor
      · simp [Finset.sum_range_succ, h0]
      · simp [Finset.sum_range_succ, h0, h1]
    | succ k ih =>
      have hf2 : P14926036138916212508.f1 (2 * k + 1 + 1) = 4 := by
        have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        rw [e]
        exact hf_even (k + 1)
      have h1 : (∑ j ∈ Finset.range (2 * (k + 1) + 1), P14926036138916212508.f1 j) =
          7 * (k + 1) + 4 := by
        have hr : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by ring
        rw [hr, Finset.sum_range_succ, ih.2, hf2]
        ring
      have h2 : (∑ j ∈ Finset.range (2 * (k + 1) + 1 + 1), P14926036138916212508.f1 j) =
          7 * (k + 1) + 7 := by
        rw [Finset.sum_range_succ, hf_odd (k + 1), h1]
      exact ⟨h1, h2⟩
  intro n
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    have hsum := (key k).1
    simp only [P14926036138916212508.a, A047346,
      A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hsum]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · subst hk
    have hsum := (key k).2
    simp only [P14926036138916212508.a, A047346,
      A047346.P15338646507102872476.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hsum]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

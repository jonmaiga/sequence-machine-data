import Prog.A011.A0110
import Mathlib.Tactic

open SequenceMachineLib

namespace A011000

theorem P1350831601775322709.correct : P1350831601775322709.Spec := by
  intro n
  have hf3 : ∀ j, P1350831601775322709.f3 j = (Nat.choose (j + 44) 44 : ℤ) := by
    intro j
    show ((Nat.choose ((j + 44) - 44 + 44) 44 : ℕ) : ℤ) = (Nat.choose (j + 44) 44 : ℤ)
    have hj : j + 44 - 44 = j := by omega
    rw [hj]
  have hf2 : ∀ j, P1350831601775322709.f2 j = (Nat.choose (j + 45) 45 : ℤ) := by
    intro j
    induction j with
    | zero =>
      have h0 : P1350831601775322709.f2 0 = P1350831601775322709.f3 0 := by
        show (∑ j ∈ Finset.range (0 + 1), P1350831601775322709.f3 j) = P1350831601775322709.f3 0
        exact Finset.sum_range_one _
      rw [h0, hf3 0]
      show ((Nat.choose 44 44 : ℕ) : ℤ) = ((Nat.choose 45 45 : ℕ) : ℤ)
      rw [Nat.choose_self, Nat.choose_self]
    | succ k ih =>
      have h : P1350831601775322709.f2 (k + 1) = P1350831601775322709.f2 k + P1350831601775322709.f3 (k + 1) := by
        show (∑ j ∈ Finset.range (k + 1 + 1), P1350831601775322709.f3 j) = (∑ j ∈ Finset.range (k + 1), P1350831601775322709.f3 j) + P1350831601775322709.f3 (k + 1)
        rw [Finset.sum_range_succ]
      rw [h, ih, hf3 (k + 1)]
      show (Nat.choose (k + 45) 45 : ℤ) + (Nat.choose (k + 45) 44 : ℤ) = (Nat.choose (k + 46) 45 : ℤ)
      have hp : Nat.choose (k + 46) 45 = Nat.choose (k + 45) 44 + Nat.choose (k + 45) 45 := Nat.choose_succ_succ (k + 45) 44
      rw [hp]
      push_cast
      ring
  have hf1 : ∀ j, P1350831601775322709.f1 j = (Nat.choose (j + 46) 46 : ℤ) := by
    intro j
    induction j with
    | zero =>
      have h0 : P1350831601775322709.f1 0 = P1350831601775322709.f2 0 := by
        show (∑ j ∈ Finset.range (0 + 1), P1350831601775322709.f2 j) = P1350831601775322709.f2 0
        exact Finset.sum_range_one _
      rw [h0, hf2 0]
      show ((Nat.choose 45 45 : ℕ) : ℤ) = ((Nat.choose 46 46 : ℕ) : ℤ)
      rw [Nat.choose_self, Nat.choose_self]
    | succ k ih =>
      have h : P1350831601775322709.f1 (k + 1) = P1350831601775322709.f1 k + P1350831601775322709.f2 (k + 1) := by
        show (∑ j ∈ Finset.range (k + 1 + 1), P1350831601775322709.f2 j) = (∑ j ∈ Finset.range (k + 1), P1350831601775322709.f2 j) + P1350831601775322709.f2 (k + 1)
        rw [Finset.sum_range_succ]
      rw [h, ih, hf2 (k + 1)]
      show (Nat.choose (k + 46) 46 : ℤ) + (Nat.choose (k + 46) 45 : ℤ) = (Nat.choose (k + 47) 46 : ℤ)
      have hp : Nat.choose (k + 47) 46 = Nat.choose (k + 46) 45 + Nat.choose (k + 46) 46 := Nat.choose_succ_succ (k + 46) 45
      rw [hp]
      push_cast
      ring
  have ha : ∀ j, P1350831601775322709.a j = (Nat.choose (j + 47) 47 : ℤ) := by
    intro j
    induction j with
    | zero =>
      have h0 : P1350831601775322709.a 0 = P1350831601775322709.f1 0 := by
        show (∑ j ∈ Finset.range (0 + 1), P1350831601775322709.f1 j) = P1350831601775322709.f1 0
        exact Finset.sum_range_one _
      rw [h0, hf1 0]
      show ((Nat.choose 46 46 : ℕ) : ℤ) = ((Nat.choose 47 47 : ℕ) : ℤ)
      rw [Nat.choose_self, Nat.choose_self]
    | succ k ih =>
      have h : P1350831601775322709.a (k + 1) = P1350831601775322709.a k + P1350831601775322709.f1 (k + 1) := by
        show (∑ j ∈ Finset.range (k + 1 + 1), P1350831601775322709.f1 j) = (∑ j ∈ Finset.range (k + 1), P1350831601775322709.f1 j) + P1350831601775322709.f1 (k + 1)
        rw [Finset.sum_range_succ]
      rw [h, ih, hf1 (k + 1)]
      show (Nat.choose (k + 47) 47 : ℤ) + (Nat.choose (k + 47) 46 : ℤ) = (Nat.choose (k + 48) 47 : ℤ)
      have hp : Nat.choose (k + 48) 47 = Nat.choose (k + 47) 46 + Nat.choose (k + 47) 47 := Nat.choose_succ_succ (k + 47) 46
      rw [hp]
      push_cast
      ring
  rw [ha n]
  show ((Nat.choose (n + 47) 47 : ℕ) : ℤ) = ((Nat.choose (n + 47 - 47 + 47) 47 : ℕ) : ℤ)
  have hn : n + 47 - 47 = n := by omega
  rw [hn]

end A011000

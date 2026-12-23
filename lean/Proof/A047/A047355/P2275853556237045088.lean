import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2+gcd(2, n)]-4` -/
theorem A047355.P2275853556237045088.correct : A047355.P2275853556237045088.Spec := by
  intro n
  have hf_pair : ∀ k : ℕ, A047355.P2275853556237045088.f1 k +
      A047355.P2275853556237045088.f1 (k + 1) = 7 := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hg1 : Nat.gcd 2 k = 2 := by
        rw [Nat.gcd_rec, hk]
        simp
      have hg2 : Nat.gcd 2 (k + 1) = 1 := by
        rw [Nat.gcd_rec, hk1]
        simp
      simp only [A047355.P2275853556237045088.f1, SequenceMachineLib.memo_apply, hg1, hg2]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hg1 : Nat.gcd 2 k = 1 := by
        rw [Nat.gcd_rec, hk]
        simp
      have hg2 : Nat.gcd 2 (k + 1) = 2 := by
        rw [Nat.gcd_rec, hk1]
        simp
      simp only [A047355.P2275853556237045088.f1, SequenceMachineLib.memo_apply, hg1, hg2]
  have hf0 : A047355.P2275853556237045088.f1 0 = 4 := by
    simp [A047355.P2275853556237045088.f1]
  have hf1 : A047355.P2275853556237045088.f1 1 = 3 := by
    simp [A047355.P2275853556237045088.f1]
  have hb0 : A047355.P9536349142779926897.a 0 = 0 := by
    have hlt : 0 < ([0, 3] : List ℕ).length := by decide
    simp only [A047355.P9536349142779926897.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb1 : A047355.P9536349142779926897.a 1 = 3 := by
    have hlt : 1 < ([0, 3] : List ℕ).length := by decide
    simp only [A047355.P9536349142779926897.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb_step : ∀ m : ℕ, A047355.P9536349142779926897.a (m + 2) =
      A047355.P9536349142779926897.a m + 7 := by
    intro m
    have hlen : ([0, 3] : List ℕ).length ≤ m + 2 := by
      have h2 : (2 : ℕ) ≤ m + 2 := by omega
      exact h2
    simp only [A047355.P9536349142779926897.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (by omega : m < m + 2)]
  have hmain : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1),
      A047355.P2275853556237045088.f1 j : ℕ) : ℤ) - 4 =
      (A047355.P9536349142779926897.a n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h0 : n = 0
      · subst h0
        simp [Finset.sum_range_succ, hf0, hb0]
      by_cases h1 : n = 1
      · subst h1
        simp [Finset.sum_range_succ, hf0, hf1, hb1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hpair : A047355.P2275853556237045088.f1 (m + 1) +
          A047355.P2275853556237045088.f1 (m + 2) = 7 := hf_pair (m + 1)
      have ih_m := ih m (by omega)
      have hsum : (∑ j ∈ Finset.range (m + 2 + 1),
          A047355.P2275853556237045088.f1 j) =
          (∑ j ∈ Finset.range (m + 1), A047355.P2275853556237045088.f1 j) + 7 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        omega
      rw [hsum]
      have hbz : (A047355.P9536349142779926897.a (m + 2) : ℤ) =
          (A047355.P9536349142779926897.a m : ℤ) + 7 := by
        have hb := hb_step m
        exact_mod_cast hb
      push_cast at ih_m ⊢
      linarith [ih_m, hbz]
  simp only [A047355.P2275853556237045088.a, A047355, SequenceMachineLib.memo_apply]
  simp only [Nat.add_sub_cancel]
  exact hmain n

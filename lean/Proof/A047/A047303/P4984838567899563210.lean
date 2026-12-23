import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(sqrt(gcd(6, n+1)))]-1` -/
theorem A047303.P4984838567899563210.correct : A047303.P4984838567899563210.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047303 (m + 1) = P14416991591289247689.a m := by
    intro m
    simp only [A047303, Nat.add_sub_cancel]
  have hgcd6 : ∀ x : ℕ, Nat.gcd 6 (x + 6) = Nat.gcd 6 x := by
    intro x
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_left _ _
      · have h2 : ((Nat.gcd 6 (x + 6) : ℕ) : ℤ) ∣ (((x + 6 : ℕ)) : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_right _ _
        have h1 : ((Nat.gcd 6 (x + 6) : ℕ) : ℤ) ∣ (6 : ℤ) := by
          exact_mod_cast Nat.gcd_dvd_left _ _
        have h3 := dvd_sub h2 h1
        push_cast at h3
        have h3' : ((Nat.gcd 6 (x + 6) : ℕ) : ℤ) ∣ (x : ℤ) := by
          simpa using h3
        exact_mod_cast h3'
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hper : ∀ k : ℕ, 7 ≤ k →
      P4984838567899563210.f1 k = P4984838567899563210.f1 (k - 6) := by
    intro k hk
    simp only [P4984838567899563210.f1, SequenceMachineLib.memo_apply]
    have e1 : k - 6 + 1 = k - 5 := by omega
    have e2 : k + 1 = (k - 5) + 6 := by omega
    rw [e1, e2, hgcd6]
  have hLstep : ∀ k : ℕ, 1 ≤ k →
      P4984838567899563210.a k =
        P4984838567899563210.a (k - 1) + (P4984838567899563210.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    simp only [P4984838567899563210.a, SequenceMachineLib.memo_apply]
    rw [hk1, Finset.sum_range_succ]
    push_cast
    ring
  have hRrec : ∀ k : ℕ, 7 ≤ k →
      P14416991591289247689.a k =
        P14416991591289247689.a (k - 1) + P14416991591289247689.a (k - 6) -
          P14416991591289247689.a (k - 7) := by
    intro k hk
    have hlen : ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length ≤ k := by
      simpa using hk
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 6 < k by omega),
      if_pos (show k - 7 < k by omega)] <;> ring
  have hR0 : P14416991591289247689.a 0 = 0 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 0 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR1 : P14416991591289247689.a 1 = 1 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 1 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR2 : P14416991591289247689.a 2 = 2 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 2 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR3 : P14416991591289247689.a 3 = 3 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 3 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR4 : P14416991591289247689.a 4 = 4 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 4 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR5 : P14416991591289247689.a 5 = 6 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 5 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  have hR6 : P14416991591289247689.a 6 = 7 := by
    simp only [P14416991591289247689.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show 6 < ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length by decide)] <;> decide
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases hn : n < 7
  · interval_cases n
    · rw [hA 0, hR0]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 1, hR1]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 2, hR2]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 3, hR3]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 4, hR4]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 5, hR5]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
    · rw [hA 6, hR6]
      norm_num [P4984838567899563210.a, P4984838567899563210.f1, Finset.sum_range_succ]
  · push_neg at hn
    have e1 := ih (n - 1) (by omega)
    have e6 := ih (n - 6) (by omega)
    have e7 := ih (n - 7) (by omega)
    rw [hA (n - 1)] at e1
    rw [hA (n - 6)] at e6
    rw [hA (n - 7)] at e7
    have hLn := hLstep n (by omega)
    have hL6 := hLstep (n - 6) (by omega)
    have earg : n - 6 - 1 = n - 7 := by omega
    rw [earg] at hL6
    rw [hA n, hRrec n hn, ← e1, ← e6, ← e7, hLn, hL6, ← hper n hn]
    ring

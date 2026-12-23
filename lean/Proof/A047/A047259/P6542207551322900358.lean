import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `dr(∑[n]²+1)+2*n` -/
theorem A047259.P6542207551322900358.correct : A047259.P6542207551322900358.Spec := by
  intro n
  have hf : ∀ j, P6542207551322900358.f1 j = j := by
    intro j
    simp [P6542207551322900358.f1]
  have hsum_eq : ∀ k, (∑ j ∈ Finset.range (k + 1), P6542207551322900358.f1 j) =
      ∑ j ∈ Finset.range (k + 1), j := by
    intro k
    exact Finset.sum_congr rfl fun j _ => hf j
  have hdr : ∀ S : ℕ, SequenceMachineLib.digitalRoot (((S ^ 2 + 1 : ℕ) : ℤ)) =
      1 + S ^ 2 % 9 := by
    intro S
    unfold SequenceMachineLib.digitalRoot
    have hne0 : S ^ 2 + 1 ≠ 0 := by omega
    have hne : (((S ^ 2 + 1 : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast hne0
    rw [if_neg hne]
    have hnat : (((S ^ 2 + 1 : ℕ) : ℤ)).natAbs = S ^ 2 + 1 := rfl
    rw [hnat]
    have hsub : S ^ 2 + 1 - 1 = S ^ 2 := by omega
    rw [hsub]
  have hA : ∀ k, P6542207551322900358.a k =
      1 + ((∑ j ∈ Finset.range (k + 1), j) ^ 2 % 9) + 2 * k := by
    intro k
    unfold P6542207551322900358.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hsum_eq k, hdr]
  have hb0 : P9768234234403488961.a 0 = 1 := by
    unfold P9768234234403488961.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : P9768234234403488961.a 1 = 4 := by
    unfold P9768234234403488961.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : P9768234234403488961.a 2 = 5 := by
    unfold P9768234234403488961.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hbrec : ∀ k, 3 ≤ k → P9768234234403488961.a k =
      P9768234234403488961.a (k - 3) + 6 := by
    intro k hk
    unfold P9768234234403488961.a
    rw [SequenceMachineLib.rec_of_le _ _ (show ([1, 4, 5] : List ℕ).length ≤ k from hk)]
    dsimp only
    rw [if_pos (show k - 3 < k by omega)]
  have hb3 : P9768234234403488961.a 3 = 7 := by
    rw [hbrec 3 (by norm_num)]
    simp [hb0]
  have hb4 : P9768234234403488961.a 4 = 10 := by
    rw [hbrec 4 (by norm_num)]
    simp [hb1]
  have hb5 : P9768234234403488961.a 5 = 11 := by
    rw [hbrec 5 (by norm_num)]
    simp [hb2]
  have hb6 : P9768234234403488961.a 6 = 13 := by
    rw [hbrec 6 (by norm_num)]
    simp [hb3]
  have hb7 : P9768234234403488961.a 7 = 16 := by
    rw [hbrec 7 (by norm_num)]
    simp [hb4]
  have hb8 : P9768234234403488961.a 8 = 17 := by
    rw [hbrec 8 (by norm_num)]
    simp [hb5]
  have hb9 : ∀ m, P9768234234403488961.a (m + 9) =
      P9768234234403488961.a m + 18 := by
    intro m
    have e1 : m + 9 - 3 = m + 6 := by omega
    have e2 : m + 6 - 3 = m + 3 := by omega
    have e3 : m + 3 - 3 = m := by omega
    rw [hbrec (m + 9) (by omega), e1, hbrec (m + 6) (by omega), e2,
      hbrec (m + 3) (by omega), e3]
  have hS9 : ∀ m, (∑ j ∈ Finset.range (m + 9 + 1), j) =
      (∑ j ∈ Finset.range (m + 1), j) + 9 * m + 45 := by
    intro m
    simp only [Finset.sum_range_succ]
    ring
  have hdr9 : ∀ m, ((∑ j ∈ Finset.range (m + 9 + 1), j) ^ 2 % 9) =
      ((∑ j ∈ Finset.range (m + 1), j) ^ 2 % 9) := by
    intro m
    have hexp : (∑ j ∈ Finset.range (m + 9 + 1), j) ^ 2 =
        (∑ j ∈ Finset.range (m + 1), j) ^ 2 +
          9 * (2 * (∑ j ∈ Finset.range (m + 1), j) * (m + 5) + 9 * (m + 5) ^ 2) := by
      rw [hS9 m]
      ring
    omega
  have hA9 : ∀ m, P6542207551322900358.a (m + 9) =
      P6542207551322900358.a m + 18 := by
    intro m
    rw [hA (m + 9), hA m, hdr9 m]
    ring
  have key : ∀ n, (P6542207551322900358.a n : ℤ) =
      (P9768234234403488961.a n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 9
      · interval_cases n <;> rw [hA] <;>
          norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
        have ih_m := ih m (by omega)
        rw [hA9 m, hb9 m]
        push_cast
        linarith [ih_m]
  have hroot : A047259 (n + 1) =
      (P9768234234403488961.a n : ℤ) := by
    unfold A047259
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
  rw [hroot]
  exact key n

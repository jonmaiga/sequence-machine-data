import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 3*n)+1` -/
theorem A047243.P6974427880154494705.correct : A047243.P6974427880154494705.Spec := by
  intro n
  have hb0 : A047243.P5660519100337839406.a 0 = 2 := by
    simp only [A047243.P5660519100337839406.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < [2, 3].length by simp)]
    decide
  have hb1 : A047243.P5660519100337839406.a 1 = 3 := by
    simp only [A047243.P5660519100337839406.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < [2, 3].length by simp)]
    decide
  have hrec : ∀ n : ℕ, 2 ≤ n →
      A047243.P5660519100337839406.a n =
        A047243.P5660519100337839406.a (n - 2) + 6 := by
    intro n hn
    simp only [A047243.P5660519100337839406.a]
    rw [SequenceMachineLib.rec_of_le _ _ (show [2, 3].length ≤ n by simpa using hn)]
    dsimp only []
    rw [if_pos (show n - 2 < n by omega)]
  have hx : ∀ m : ℕ, Nat.xor 1 (3 * (m + 2)) + 1 =
      (Nat.xor 1 (3 * m) + 1) + 6 := by
    intro m
    rcases Nat.even_or_odd (3 * m) with he | ho
    · have he2 : Even (3 * (m + 2)) := by
        obtain ⟨k, hk⟩ := he
        exact ⟨k + 3, by omega⟩
      have e1 : Nat.xor 1 (3 * (m + 2)) = 3 * (m + 2) + 1 := by
        simpa [Nat.xor_comm] using Nat.xor_one_of_even he2
      have e2 : Nat.xor 1 (3 * m) = 3 * m + 1 := by
        simpa [Nat.xor_comm] using Nat.xor_one_of_even he
      omega
    · have ho2 : Odd (3 * (m + 2)) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k + 3, by omega⟩
      have hm : 1 ≤ 3 * m := by
        obtain ⟨k, hk⟩ := ho
        omega
      have e1 : Nat.xor 1 (3 * (m + 2)) = 3 * (m + 2) - 1 := by
        simpa [Nat.xor_comm] using Nat.xor_one_of_odd ho2
      have e2 : Nat.xor 1 (3 * m) = 3 * m - 1 := by
        simpa [Nat.xor_comm] using Nat.xor_one_of_odd ho
      omega
  have key : ∀ n : ℕ, Nat.xor 1 (3 * n) + 1 =
      A047243.P5660519100337839406.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · by_cases h0 : n = 0
        · subst h0
          rw [hb0]
          decide
        · have h1eq : n = 1 := by omega
          subst h1eq
          rw [hb1]
          decide
      · have hn2 : 2 ≤ n := by omega
        rw [hrec n hn2]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [hx m]
        simp only [Nat.add_sub_cancel]
        rw [ih m (by omega)]
  have hk := key n
  simp only [P6974427880154494705.a, A047243, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact_mod_cast hk

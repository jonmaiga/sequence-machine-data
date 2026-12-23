import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3/(4-a(n-3))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047376.P5753938735293734619.correct : A047376.P5753938735293734619.Spec := by
  have hf_step : ∀ m : ℕ, A047376.P5753938735293734619.f1 (m + 4) =
      3 / (4 - A047376.P5753938735293734619.f1 (m + 1)) := by
    intro m
    have h := SequenceMachineLib.rec_of_le (α := ℚ) [1, 3, 1, 3]
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := m + 4) (by simp)
    have hlt : m + 1 < m + 4 := by omega
    have hsub : m + 4 - 3 = m + 1 := by omega
    simpa [A047376.P5753938735293734619.f1, hlt, hsub] using h
  have hb_step : ∀ m : ℕ, A047376.P16363263419380333710.a (m + 4) =
      A047376.P16363263419380333710.a (m + 3) +
      A047376.P16363263419380333710.a (m + 1) -
      A047376.P16363263419380333710.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4) (by simp)
    have h1 : m + 4 - 1 = m + 3 := by omega
    have h2 : m + 4 - 3 = m + 1 := by omega
    have h3 : m + 4 - 4 = m := by omega
    have hlt3 : m + 3 < m + 4 := by omega
    have hlt1 : m + 1 < m + 4 := by omega
    have hlt0 : m < m + 4 := by omega
    simpa [A047376.P16363263419380333710.a, h1, h2, h3, hlt3, hlt1, hlt0] using h
  have ha_sum : ∀ n : ℕ, A047376.P5753938735293734619.a n =
      ∑ j ∈ Finset.range (n + 1), A047376.P5753938735293734619.f1 j := by
    intro n
    simp [A047376.P5753938735293734619.a]
  have ha_succ : ∀ n : ℕ, A047376.P5753938735293734619.a (n + 1) =
      A047376.P5753938735293734619.a n +
      A047376.P5753938735293734619.f1 (n + 1) := by
    intro n
    rw [ha_sum (n + 1), ha_sum n, Finset.sum_range_succ]
  have hf0 : A047376.P5753938735293734619.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [1, 3, 1, 3]
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 0) (by simp)
    simpa [A047376.P5753938735293734619.f1] using h
  have hf1 : A047376.P5753938735293734619.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [1, 3, 1, 3]
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 1) (by simp)
    simpa [A047376.P5753938735293734619.f1] using h
  have hf2 : A047376.P5753938735293734619.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [1, 3, 1, 3]
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 2) (by simp)
    simpa [A047376.P5753938735293734619.f1] using h
  have hf3 : A047376.P5753938735293734619.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [1, 3, 1, 3]
      (fun n f1 => 3 / (4 - f1 (n - 3))) (n := 3) (by simp)
    simpa [A047376.P5753938735293734619.f1] using h
  have hb0 : A047376.P16363263419380333710.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by simp)
    simpa [A047376.P16363263419380333710.a] using h
  have hb1 : A047376.P16363263419380333710.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by simp)
    simpa [A047376.P16363263419380333710.a] using h
  have hb2 : A047376.P16363263419380333710.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by simp)
    simpa [A047376.P16363263419380333710.a] using h
  have hb3 : A047376.P16363263419380333710.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 4, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by simp)
    simpa [A047376.P16363263419380333710.a] using h
  have key : ∀ n : ℕ, A047376.P5753938735293734619.a n =
      ((A047376.P16363263419380333710.a n : ℤ) : ℚ) ∧
      (A047376.P5753938735293734619.f1 n = 1 ∨
      A047376.P5753938735293734619.f1 n = 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n IH =>
      by_cases hn : n < 4
      · interval_cases n <;>
          norm_num [ha_sum, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have IH3 := IH (m + 3) (by omega)
        have IH1 := IH (m + 1) (by omega)
        have IH0 := IH m (by omega)
        have hfmem : A047376.P5753938735293734619.f1 (m + 1) = 1 ∨
            A047376.P5753938735293734619.f1 (m + 1) = 3 := IH1.2
        have hfm : A047376.P5753938735293734619.f1 (m + 4) =
            A047376.P5753938735293734619.f1 (m + 1) := by
          rw [hf_step m]
          rcases hfmem with h | h
          · rw [h]; norm_num
          · rw [h]; norm_num
        have hfmem4 : A047376.P5753938735293734619.f1 (m + 4) = 1 ∨
            A047376.P5753938735293734619.f1 (m + 4) = 3 := by
          rw [hfm]; exact hfmem
        have ha1diff : A047376.P5753938735293734619.a (m + 1) =
            A047376.P5753938735293734619.a m +
            A047376.P5753938735293734619.f1 (m + 1) := ha_succ m
        have ha4 : A047376.P5753938735293734619.a (m + 4) =
            A047376.P5753938735293734619.a (m + 3) +
            A047376.P5753938735293734619.f1 (m + 4) := ha_succ (m + 3)
        have haeq : A047376.P5753938735293734619.a (m + 4) =
            ((A047376.P16363263419380333710.a (m + 4) : ℤ) : ℚ) := by
          have hb4 : ((A047376.P16363263419380333710.a (m + 4) : ℤ) : ℚ) =
              ((A047376.P16363263419380333710.a (m + 3) : ℤ) : ℚ) +
              ((A047376.P16363263419380333710.a (m + 1) : ℤ) : ℚ) -
              ((A047376.P16363263419380333710.a m : ℤ) : ℚ) := by
            rw [hb_step m]
            simp only [Int.cast_add, Int.cast_sub]
          rw [ha4, hfm, hb4, ← IH3.1, ← IH1.1, ← IH0.1, ha1diff]
          ring
        exact ⟨haeq, hfmem4⟩
  intro n
  simpa [A047376] using (key n).1

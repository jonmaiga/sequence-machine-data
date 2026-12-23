import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round((2*A047339(n+1)+1)/2)` -/
theorem A047364.P12052236172553004987.correct : A047364.P12052236172553004987.Spec := by
  have recC : ∀ n, 4 ≤ n → A047364.P6091633767157942556.a n =
      A047364.P6091633767157942556.a (n - 1) +
      A047364.P6091633767157942556.a (n - 3) -
      A047364.P6091633767157942556.a (n - 4) := by
    intro n hn
    unfold A047364.P6091633767157942556.a
    rw [SequenceMachineLib.rec_of_le _ _ hn]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have recB : ∀ n, 4 ≤ n → A047339.P14315633760646662671.a n =
      A047339.P14315633760646662671.a (n - 1) +
      A047339.P14315633760646662671.a (n - 3) -
      A047339.P14315633760646662671.a (n - 4) := by
    intro n hn
    unfold A047339.P14315633760646662671.a
    rw [SequenceMachineLib.rec_of_le _ _ hn]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have C0 : A047364.P6091633767157942556.a 0 = 3 := by
    unfold A047364.P6091633767157942556.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have C1 : A047364.P6091633767157942556.a 1 = 4 := by
    unfold A047364.P6091633767157942556.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have C2 : A047364.P6091633767157942556.a 2 = 5 := by
    unfold A047364.P6091633767157942556.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have C3 : A047364.P6091633767157942556.a 3 = 10 := by
    unfold A047364.P6091633767157942556.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have B0 : A047339.P14315633760646662671.a 0 = 2 := by
    unfold A047339.P14315633760646662671.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have B1 : A047339.P14315633760646662671.a 1 = 3 := by
    unfold A047339.P14315633760646662671.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have B2 : A047339.P14315633760646662671.a 2 = 4 := by
    unfold A047339.P14315633760646662671.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have B3 : A047339.P14315633760646662671.a 3 = 9 := by
    unfold A047339.P14315633760646662671.a
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have key : ∀ n, A047364.P6091633767157942556.a n =
        A047339.P14315633760646662671.a n + 1 ∧
      0 ≤ A047339.P14315633760646662671.a n ∧
      (1 ≤ n → A047339.P14315633760646662671.a (n - 1) ≤
        A047339.P14315633760646662671.a n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [C0, C1, C2, C3, B0, B1, B2, B3]
      · have h4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hm3 : A047339.P14315633760646662671.a (n - 4) ≤
            A047339.P14315633760646662671.a (n - 3) := by
          have hmono := ih3.2.2 (by omega)
          have e : n - 3 - 1 = n - 4 := by omega
          rw [e] at hmono
          exact hmono
        have hpos1 := ih1.2.1
        refine ⟨?_, ?_, ?_⟩
        · rw [recC n h4, recB n h4, ih1.1, ih3.1, ih4.1]
          ring
        · rw [recB n h4]
          omega
        · intro _
          rw [recB n h4]
          omega
  intro n
  have hBnn : 0 ≤ A047339.P14315633760646662671.a n := (key n).2.1
  have hEq : A047364.P6091633767157942556.a n =
      A047339.P14315633760646662671.a n + 1 := (key n).1
  simp only [A047364.P12052236172553004987.a, SequenceMachineLib.memo_apply,
    A047364, A047339, Nat.add_sub_cancel]
  push_cast
  rw [hEq]
  unfold SequenceMachineLib.roundAway
  have hBq : (0 : ℚ) ≤ (A047339.P14315633760646662671.a n : ℚ) := by
    exact_mod_cast hBnn
  have hx : (0 : ℚ) ≤ (2 * (A047339.P14315633760646662671.a n : ℚ) + 1) / 2 := by
    linarith
  rw [if_pos hx]
  have harg : (2 * (A047339.P14315633760646662671.a n : ℚ) + 1) / 2 + 1 / 2 =
      ((A047339.P14315633760646662671.a n + 1 : ℤ) : ℚ) := by
    push_cast
    ring
  rw [harg]
  simp

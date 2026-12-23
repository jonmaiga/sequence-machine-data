import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047258(n+1)+A008620(n)` -/
theorem A047321.P7958352281059200595.correct : A047321.P7958352281059200595.Spec := by
  intro n
  have hb0 : A047258.P9073791806533743364.a 0 = 0 := by
    unfold A047258.P9073791806533743364.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([(0 : ℤ), 4, 5, 6] : List ℤ).length by decide)]
    simp
  have hb1 : A047258.P9073791806533743364.a 1 = 4 := by
    unfold A047258.P9073791806533743364.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([(0 : ℤ), 4, 5, 6] : List ℤ).length by decide)]
    simp
  have hb2 : A047258.P9073791806533743364.a 2 = 5 := by
    unfold A047258.P9073791806533743364.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([(0 : ℤ), 4, 5, 6] : List ℤ).length by decide)]
    simp
  have hb3 : A047258.P9073791806533743364.a 3 = 6 := by
    unfold A047258.P9073791806533743364.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([(0 : ℤ), 4, 5, 6] : List ℤ).length by decide)]
    simp
  have hb_exp : ∀ k : ℕ, 4 ≤ k → A047258.P9073791806533743364.a k =
      A047258.P9073791806533743364.a (k - 1) + A047258.P9073791806533743364.a (k - 3) -
        A047258.P9073791806533743364.a (k - 4) := by
    intro k hk
    have hlen : ([(0 : ℤ), 4, 5, 6] : List ℤ).length ≤ k := by
      show 4 ≤ k
      exact hk
    unfold A047258.P9073791806533743364.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
      if_pos (show k - 4 < k by omega)]
  have hb_form : ∀ k : ℕ, A047258.P9073791806533743364.a k =
      if k % 3 = 0 then (2 * (k : ℤ)) else if k % 3 = 1 then (2 * (k : ℤ) + 2) else (2 * (k : ℤ) + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
        · rw [hb2]; norm_num
        · rw [hb3]; norm_num
      · rw [hb_exp k (by omega), ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        have hkmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkmod with h | h | h
        · have h1 : (k - 1) % 3 = 2 := by omega
          have h3 : (k - 3) % 3 = 0 := by omega
          have h4 : (k - 4) % 3 = 2 := by omega
          simp [h, h1, h3, h4]; omega
        · have h1 : (k - 1) % 3 = 0 := by omega
          have h3 : (k - 3) % 3 = 1 := by omega
          have h4 : (k - 4) % 3 = 0 := by omega
          simp [h, h1, h3, h4]; omega
        · have h1 : (k - 1) % 3 = 1 := by omega
          have h3 : (k - 3) % 3 = 2 := by omega
          have h4 : (k - 4) % 3 = 1 := by omega
          simp [h, h1, h3, h4]; omega
  have hc0 : A047321.P4063445747886517755.a 0 = 1 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([(1 : ℤ), 5, 6, 8] : List ℤ).length by decide)]
    simp
  have hc1 : A047321.P4063445747886517755.a 1 = 5 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([(1 : ℤ), 5, 6, 8] : List ℤ).length by decide)]
    simp
  have hc2 : A047321.P4063445747886517755.a 2 = 6 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([(1 : ℤ), 5, 6, 8] : List ℤ).length by decide)]
    simp
  have hc3 : A047321.P4063445747886517755.a 3 = 8 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([(1 : ℤ), 5, 6, 8] : List ℤ).length by decide)]
    simp
  have hc_exp : ∀ k : ℕ, 4 ≤ k → A047321.P4063445747886517755.a k =
      A047321.P4063445747886517755.a (k - 1) + A047321.P4063445747886517755.a (k - 3) -
        A047321.P4063445747886517755.a (k - 4) := by
    intro k hk
    have hlen : ([(1 : ℤ), 5, 6, 8] : List ℤ).length ≤ k := by
      show 4 ≤ k
      exact hk
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
      if_pos (show k - 4 < k by omega)]
  have hc_form : ∀ k : ℕ, A047321.P4063445747886517755.a k =
      if k % 3 = 0 then (2 * (k : ℤ) + ((k / 3 : ℕ) : ℤ) + 1)
      else if k % 3 = 1 then (2 * (k : ℤ) + 2 + ((k / 3 : ℕ) : ℤ) + 1)
      else (2 * (k : ℤ) + 1 + ((k / 3 : ℕ) : ℤ) + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [hc0]; norm_num
        · rw [hc1]; norm_num
        · rw [hc2]; norm_num
        · rw [hc3]; norm_num
      · rw [hc_exp k (by omega), ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        split_ifs <;> omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : ((m / 3 : ℕ) : ℚ) ≤ (m : ℚ) / 3 := by
      have h : 3 * (m / 3) ≤ m := by omega
      have hq : (((3 * (m / 3) : ℕ)) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
      push_cast at hq
      linarith
    have h2 : (m : ℚ) / 3 < ((m / 3 : ℕ) : ℚ) + 1 := by
      have h : m < 3 * (m / 3 + 1) := by omega
      have hq : (m : ℚ) < (((3 * (m / 3 + 1) : ℕ)) : ℚ) := by exact_mod_cast h
      push_cast at hq
      linarith
    constructor
    · simp only [Int.cast_natCast]
      exact h1
    · simp only [Int.cast_natCast]
      exact h2
  have hL : P7958352281059200595.a n = A047258 (n + 1) + A008620 n := by
    simp only [A047321.P7958352281059200595.a, SequenceMachineLib.memo_apply]
  have h258 : A047258 (n + 1) = A047258.P9073791806533743364.a n := by
    simp [A047258]
  have h8620 : A008620 n = ⌊(n : ℚ) / 3⌋ + 1 := by
    simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
  have h321 : A047321 (n + 1) = A047321.P4063445747886517755.a n := by
    simp [A047321]
  rw [hL, h258, h8620, h321, hfloor n, hb_form n, hc_form n]
  split_ifs <;> omega

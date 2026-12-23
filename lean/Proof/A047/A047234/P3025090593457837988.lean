import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[floor((2/3-n)²)]` -/
theorem A047234.P3025090593457837988.correct : A047234.P3025090593457837988.Spec := by
  have hfloor : ∀ (z : ℤ) (q : ℚ), 0 ≤ q → q < 1 → ⌊(z : ℚ) + q⌋ = z := by
    intro z q h0 h1
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hf0 : ∀ k : ℕ, P3025090593457837988.f1 (3 * k) = 9 * (k : ℤ) ^ 2 - 4 * (k : ℤ) := by
    intro k
    have heq : ((2 : ℚ) / 3 - ((3 * k : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 - 4 * (k : ℤ)) : ℤ) : ℚ) + 4 / 9 := by
      push_cast
      ring
    simp only [P3025090593457837988.f1, SequenceMachineLib.memo_apply]
    rw [heq]
    exact hfloor _ _ (by norm_num) (by norm_num)
  have hf1 : ∀ k : ℕ, P3025090593457837988.f1 (3 * k + 1) = 9 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
    intro k
    have heq : ((2 : ℚ) / 3 - ((3 * k + 1 : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) : ℤ) : ℚ) + 1 / 9 := by
      push_cast
      ring
    simp only [P3025090593457837988.f1, SequenceMachineLib.memo_apply]
    rw [heq]
    exact hfloor _ _ (by norm_num) (by norm_num)
  have hf2 : ∀ k : ℕ, P3025090593457837988.f1 (3 * k + 2) =
      9 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1 := by
    intro k
    have heq : ((2 : ℚ) / 3 - ((3 * k + 2 : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 1) : ℤ) : ℚ) + 7 / 9 := by
      push_cast
      ring
    simp only [P3025090593457837988.f1, SequenceMachineLib.memo_apply]
    rw [heq]
    exact hfloor _ _ (by norm_num) (by norm_num)
  have hA : ∀ m : ℕ, P3025090593457837988.a m =
      if m % 3 = 1 then 2 * (m : ℤ) - 1 else 2 * (m : ℤ) := by
    intro m
    have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm3 with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      subst hk
      simp only [P3025090593457837988.a, SequenceMachineLib.memo_apply]
      rw [hf0 k, hf1 k, if_neg (by omega)]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      subst hk
      simp only [P3025090593457837988.a, SequenceMachineLib.memo_apply]
      rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, hf1 k, hf2 k, if_pos (by omega)]
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      subst hk
      simp only [P3025090593457837988.a, SequenceMachineLib.memo_apply]
      rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, hf2 k, hf0 (k + 1), if_neg (by omega)]
      push_cast
      ring
  have hb0 : P14533108991925136628.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P14533108991925136628.a] using h
  have hb1 : P14533108991925136628.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P14533108991925136628.a] using h
  have hb2 : P14533108991925136628.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P14533108991925136628.a] using h
  have hb3 : P14533108991925136628.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P14533108991925136628.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m → P14533108991925136628.a m =
      P14533108991925136628.a (m - 1) + P14533108991925136628.a (m - 3) -
        P14533108991925136628.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by show 4 ≤ m; omega)
    simp only [P14533108991925136628.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hB : ∀ m : ℕ, P14533108991925136628.a m =
      if m % 3 = 1 then 2 * (m : ℤ) - 1 else 2 * (m : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
    · rw [hrec m (by omega), ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
      split_ifs <;> omega
  have hR : ∀ m : ℕ, A047234 (m + 1) =
      if m % 3 = 1 then 2 * (m : ℤ) - 1 else 2 * (m : ℤ) := by
    intro m
    simp only [A047234, Nat.add_sub_cancel]
    exact hB m
  show ∀ n, P3025090593457837988.a n = A047234 (n + 1)
  intro n
  rw [hA n, hR n]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*(n+1)-A271324(n)` -/
theorem A047307.P17280503905931603675.correct : A047307.P17280503905931603675.Spec := by
  intro n
  have hfloor : ∀ (m d : ℕ), ⌊((m : ℚ) / (d : ℚ))⌋ = (((m / d : ℕ)) : ℤ) := by
    intro m d
    rw [Int.floor_div_natCast, Int.floor_natCast]
    simp
  have h271 : ∀ m : ℕ, A271324 m = (((m + m / 4 + m % 4 : ℕ)) : ℤ) := by
    intro m
    have hf4 := hfloor m 4
    simp only [Nat.cast_ofNat] at hf4
    show (m : ℤ) + ⌊(m : ℚ) / 4⌋ + (((m % 4 : ℕ)) : ℤ) = (((m + m / 4 + m % 4 : ℕ)) : ℤ)
    rw [hf4]
    push_cast
    ring
  have hb0 : P8705197779479072649.a 0 = 3 := by
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb1 : P8705197779479072649.a 1 = 4 := by
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb2 : P8705197779479072649.a 2 = 5 := by
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb3 : P8705197779479072649.a 3 = 6 := by
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb4 : P8705197779479072649.a 4 = 10 := by
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 10
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hstep : ∀ m : ℕ, 5 ≤ m → P8705197779479072649.a m =
      P8705197779479072649.a (m - 1) + P8705197779479072649.a (m - 4) -
        P8705197779479072649.a (m - 5) := by
    intro m hm
    show SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) m =
      SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 1) +
      SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 4) -
      SequenceMachineLib.rec [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (m - 5)
    rw [SequenceMachineLib.rec_of_le _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
  have key : ∀ k : ℕ, P8705197779479072649.a k = (3 * (k + 1) : ℤ) - A271324 k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 5
    · interval_cases k <;> simp only [hb0, hb1, hb2, hb3, hb4, h271] <;> norm_num
    · have hk5 : 5 ≤ k := by omega
      rw [hstep k hk5, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega),
        h271 k, h271 (k - 1), h271 (k - 4), h271 (k - 5)]
      push_cast
      omega
  show (3 * (n + 1) : ℤ) - A271324 n = P8705197779479072649.a n
  rw [key n]

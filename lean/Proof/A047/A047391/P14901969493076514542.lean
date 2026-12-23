import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+7` with `a(0)=1, a(1)=3, a(2)=5` -/
theorem A047391.P14901969493076514542.correct : A047391.P14901969493076514542.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hR : ∀ k : ℕ, A047391 (k + 1) =
      (k : ℤ) + ⌊((4 * (k + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    intro k
    simp only [A047391, P4342711291905320168.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
  have ha0 : P14901969493076514542.a 0 = 1 := by
    unfold P14901969493076514542.a
    rw [@SequenceMachineLib.rec_of_lt ℕ _ [1, 3, 5] (fun n a => a (n - 3) + 7) 0
      (by decide)]
    decide
  have ha1 : P14901969493076514542.a 1 = 3 := by
    unfold P14901969493076514542.a
    rw [@SequenceMachineLib.rec_of_lt ℕ _ [1, 3, 5] (fun n a => a (n - 3) + 7) 1
      (by decide)]
    decide
  have ha2 : P14901969493076514542.a 2 = 5 := by
    unfold P14901969493076514542.a
    rw [@SequenceMachineLib.rec_of_lt ℕ _ [1, 3, 5] (fun n a => a (n - 3) + 7) 2
      (by decide)]
    decide
  have hstep : ∀ k : ℕ, 3 ≤ k →
      P14901969493076514542.a k = P14901969493076514542.a (k - 3) + 7 := by
    intro k hk
    unfold P14901969493076514542.a
    rw [@SequenceMachineLib.rec_of_le ℕ _ [1, 3, 5] (fun n a => a (n - 3) + 7) k
      (by simpa using hk)]
    simp [show k - 3 < k by omega]
  have hfloor4 : ∀ x : ℚ, ⌊x + ((4 : ℤ) : ℚ)⌋ = ⌊x⌋ + 4 := by
    intro x
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    push_cast
    constructor <;> linarith
  by_cases hn : n < 3
  · interval_cases n
    · rw [ha0, hR 0]
      norm_num
    · rw [ha1, hR 1]
      norm_num
    · rw [ha2, hR 2]
      norm_num
  · push_neg at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have harg : ((4 * ((((m + 3 : ℕ) : ℤ) + 1)) : ℤ) - 1 : ℚ) / 3 =
        ((4 * (m + 1) : ℤ) - 1 : ℚ) / 3 + ((4 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hstep (m + 3) (by omega)]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [ih m (by omega), hR m, hR (m + 3), harg, hfloor4]
    push_cast
    ring

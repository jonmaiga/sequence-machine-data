import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=2, a(5)=1` -/
theorem A047256.P16565345295935587342.correct : A047256.P16565345295935587342.Spec := by
  intro n
  have hf : ∀ k : ℕ, P16565345295935587342.f1 k =
      if k = 0 then 0 else if k % 5 = 4 then 2 else 1 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 6
    · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 2, 1]
        (fun n f1 => f1 (n - 5)) (n := k) hk
      interval_cases k <;> simpa [P16565345295935587342.f1] using h
    · have hk6 : 6 ≤ k := by omega
      have hlen : ([0, 1, 1, 1, 2, 1] : List ℕ).length ≤ k := by
        show 6 ≤ k
        omega
      have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 2, 1]
        (fun n f1 => f1 (n - 5)) (n := k) hlen
      have hlt : k - 5 < k := by omega
      have h2 : P16565345295935587342.f1 k = P16565345295935587342.f1 (k - 5) := by
        simpa [P16565345295935587342.f1, hlt] using h
      have ih2 := ih (k - 5) (by omega)
      rw [h2, ih2]
      have hmod : (k - 5) % 5 = k % 5 := by omega
      simp [(show k ≠ 0 by omega), (show k - 5 ≠ 0 by omega), hmod]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P16565345295935587342.f1 j =
      n + (n + 1) / 5 := by
    intro n
    induction n with
    | zero => simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hmod : (k + 1) % 5 = 4
      · rw [if_neg (show ¬ (k + 1 = 0) by omega), if_pos hmod]
        omega
      · rw [if_neg (show ¬ (k + 1 = 0) by omega), if_neg hmod]
        omega
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hle : 5 * ((n + 1) / 5) ≤ n + 1 := by omega
    have hlt : n + 1 < (((n + 1) / 5) + 1) * 5 := by omega
    have hleQ : (5 : ℚ) * (((n + 1) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
      exact_mod_cast hle
    have hltQ : (n : ℚ) + 1 < ((((n + 1) / 5 : ℕ) : ℚ) + 1) * 5 := by
      exact_mod_cast hlt
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha : P16565345295935587342.a n =
      ∑ j ∈ Finset.range (n + 1), P16565345295935587342.f1 j := by
    simp only [P16565345295935587342.a, SequenceMachineLib.memo_apply]
  have he : n + 1 - 1 = n := by omega
  have hb : A047256 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 1) / 5⌋ := by
    simp only [A047256, A047256.P10615447941484584023.a,
      SequenceMachineLib.memo_apply, he]
    push_cast
    ring
  rw [ha, hsum n, hb, hfloor]
  push_cast
  ring

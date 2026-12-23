import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A243520(n)-2*n` -/
theorem A047335.P7666278327861526659.correct : A047335.P7666278327861526659.Spec := by
  intro n0
  refine Nat.strong_induction_on n0 ?_
  intro n IH
  have Hb : ∀ m : ℕ, A243520 m - 2 * (m : ℤ) =
      7 * ((m / 2 : ℕ) : ℤ) + 6 * ((m % 2 : ℕ) : ℤ) := by
    intro m
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with hmod | hmod
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hceil : ⌈((2 * k : ℕ) : ℚ) / 2⌉ = (k : ℤ) := by
        have hq : ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) := by
          push_cast
          ring
        rw [hq]
        simp
      have hd : (2 * k) / 2 = k := by omega
      have hm2 : (2 * k) % 2 = 0 := by omega
      simp only [A243520, A243520.P14626379461009660683.a, SequenceMachineLib.memo_apply]
      rw [hceil, hd, hm2]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      have hceil : ⌈((2 * k + 1 : ℕ) : ℚ) / 2⌉ = (k : ℤ) + 1 := by
        have hq : ((2 * k + 1 : ℕ) : ℚ) / 2 = (k : ℚ) + 1 / 2 := by
          push_cast
          ring
        rw [hq, Int.ceil_eq_iff]
        constructor <;> push_cast <;> linarith
      have hd : (2 * k + 1) / 2 = k := by omega
      have hm2 : (2 * k + 1) % 2 = 1 := by omega
      simp only [A243520, A243520.P14626379461009660683.a, SequenceMachineLib.memo_apply]
      rw [hceil, hd, hm2]
      push_cast
      ring
  have hP : ∀ m : ℕ, P7666278327861526659.a m =
      7 * ((m / 2 : ℕ) : ℤ) + 6 * ((m % 2 : ℕ) : ℤ) := by
    intro m
    simp only [P7666278327861526659.a, SequenceMachineLib.memo_apply]
    exact Hb m
  have hA : ∀ m : ℕ, A047335 (m + 1) =
      SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] m := by
    intro m
    simp only [A047335, P12690124925231980011.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hf0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hf1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hf0]
  have hf2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hf0, hf1]
  rw [hP n, hA n]
  by_cases hn : n < 3
  · interval_cases n <;> simp [hf0, hf1, hf2]
  · have hn3 : 3 ≤ n := by omega
    have hrec := SequenceMachineLib.ogf_eq_lags [0, 6, 1] [1, -1, -1, 1] n
      (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [List.length_cons, List.length_nil]; omega)
    simp [Finset.sum_range_succ] at hrec
    have e1 := IH (n - 1) (by omega)
    have e2 := IH (n - 2) (by omega)
    have e3 := IH (n - 3) (by omega)
    rw [hP (n - 1), hA (n - 1)] at e1
    rw [hP (n - 2), hA (n - 2)] at e2
    rw [hP (n - 3), hA (n - 3)] at e3
    rw [hrec, ← e1, ← e2, ← e3]
    omega

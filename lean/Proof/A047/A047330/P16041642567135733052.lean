import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n+Δ[floor(n²/5)]` -/
theorem A047330.P16041642567135733052.correct : A047330.P16041642567135733052.Spec := by
  intro n
  have hshiftF : ∀ m : ℕ, P16041642567135733052.f1 (m + 5) =
      P16041642567135733052.f1 m + (2 * (m : ℤ) + 5) := by
    intro m
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    have heq : (((m + 5 : ℕ) : ℚ) ^ 2) / 5 =
        ((m : ℚ) ^ 2) / 5 + ((2 * (m : ℤ) + 5 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  have hshiftA : ∀ m : ℕ, P16041642567135733052.a (m + 5) =
      P16041642567135733052.a m + 7 := by
    intro m
    have h1 : P16041642567135733052.f1 (m + 5 + 1) =
        P16041642567135733052.f1 (m + 1) + (2 * ((m + 1 : ℕ) : ℤ) + 5) :=
      hshiftF (m + 1)
    have h2 := hshiftF m
    simp only [P16041642567135733052.a, SequenceMachineLib.memo_apply]
    rw [h1, h2]
    push_cast
    ring
  have hrecA : ∀ n : ℕ, 6 ≤ n → P16041642567135733052.a n =
      P16041642567135733052.a (n - 1) + P16041642567135733052.a (n - 5) -
        P16041642567135733052.a (n - 6) := by
    intro n hn
    have e1 : P16041642567135733052.a n = P16041642567135733052.a (n - 5) + 7 := by
      have h := hshiftA (n - 5)
      rwa [show n - 5 + 5 = n by omega] at h
    have e2 : P16041642567135733052.a (n - 1) =
        P16041642567135733052.a (n - 6) + 7 := by
      have h := hshiftA (n - 6)
      rwa [show n - 6 + 5 = n - 1 by omega] at h
    omega
  have hb0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hf0 : P16041642567135733052.f1 0 = 0 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf1 : P16041642567135733052.f1 1 = 0 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf2 : P16041642567135733052.f1 2 = 0 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf3 : P16041642567135733052.f1 3 = 1 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf4 : P16041642567135733052.f1 4 = 3 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf5 : P16041642567135733052.f1 5 = 5 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have hf6 : P16041642567135733052.f1 6 = 7 := by
    simp only [P16041642567135733052.f1, SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    constructor <;> norm_num
  have ha0 : P16041642567135733052.a 0 = 0 := by
    simp [P16041642567135733052.a, hf0, hf1]
  have ha1 : P16041642567135733052.a 1 = 1 := by
    simp [P16041642567135733052.a, hf1, hf2]
  have ha2 : P16041642567135733052.a 2 = 3 := by
    simp [P16041642567135733052.a, hf2, hf3]
  have ha3 : P16041642567135733052.a 3 = 5 := by
    simp [P16041642567135733052.a, hf3, hf4]
  have ha4 : P16041642567135733052.a 4 = 6 := by
    simp [P16041642567135733052.a, hf4, hf5]
  have ha5 : P16041642567135733052.a 5 = 7 := by
    simp [P16041642567135733052.a, hf5, hf6]
  have hrecB : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
          SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
          SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
      (by exact hn) (by show 7 ≤ n + 1; omega)
    simp [Finset.sum_range_succ] at h
    omega
  have hR : ∀ k : ℕ, A047330 (k + 1) =
      SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp only [A047330, A047330.P14598785486968771483.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hR n]
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 6
    · interval_cases n <;> simp only [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
    · have hn6 : 6 ≤ n := by omega
      have eB := hrecB n hn6
      have eA := hrecA n hn6
      rw [eB, ← IH (n - 1) (by omega), ← IH (n - 5) (by omega), ← IH (n - 6) (by omega)]
      exact eA

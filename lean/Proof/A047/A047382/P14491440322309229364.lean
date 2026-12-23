import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(7/3*ceil(3*n/2))` -/
theorem A047382.P14491440322309229364.correct : A047382.P14491440322309229364.Spec := by
  intro n
  have hev : ∀ k : ℕ, ⌈(7 : ℚ) / 3 * (⌈(3 * ((2 * k : ℕ) : ℚ)) / 2⌉ : ℚ)⌉ = 7 * (k : ℤ) := by
    intro k
    have h1 : ⌈(3 * ((2 * k : ℕ) : ℚ)) / 2⌉ = 3 * (k : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith
    rw [h1, Int.ceil_eq_iff]
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hodd : ∀ k : ℕ, ⌈(7 : ℚ) / 3 * (⌈(3 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌉ : ℚ)⌉ = 7 * (k : ℤ) + 5 := by
    intro k
    have h1 : ⌈(3 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌉ = 3 * (k : ℤ) + 2 := by
      rw [Int.ceil_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith
    rw [h1, Int.ceil_eq_iff]
    push_cast
    refine ⟨?_, ?_⟩ <;> linarith
  have hrec : ∀ m : ℕ, ⌈(7 : ℚ) / 3 * (⌈(3 * (((m + 1 : ℕ)) : ℚ)) / 2⌉ : ℚ)⌉ = 7 * ((m : ℤ) + 2) - ⌈(7 : ℚ) / 3 * (⌈(3 * (m : ℚ)) / 2⌉ : ℚ)⌉ - 9 := by
    intro m
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨k, hk⟩ := hm
      have hk2 : m = 2 * k := by omega
      rw [hk2, hodd k, hev k]
      push_cast
      ring
    · obtain ⟨k, hk⟩ := hm
      rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hev (k + 1), hodd k]
      push_cast
      ring
  have hmain : ∀ m : ℕ, P7666088455482329540.a m = ⌈(7 : ℚ) / 3 * (⌈(3 * (m : ℚ)) / 2⌉ : ℚ)⌉ := by
    intro m
    induction m with
    | zero =>
      have hlen0 : 0 < ([0] : List ℤ).length := by simp
      simp only [P7666088455482329540.a]
      rw [SequenceMachineLib.rec_of_lt [0] _ hlen0]
      simp
    | succ m ih =>
      have hlen : ([0] : List ℤ).length ≤ m + 1 := by simp
      have hb : P7666088455482329540.a (m + 1) = 7 * ((m : ℤ) + 2) - P7666088455482329540.a m - 9 := by
        simp only [P7666088455482329540.a]
        rw [SequenceMachineLib.rec_of_le [0] _ hlen]
        simp only [Nat.add_sub_cancel]
        rw [if_pos (show m < m + 1 by omega)]
        push_cast
        ring
      rw [hb, ih, hrec m]
  simp only [P14491440322309229364.a, SequenceMachineLib.memo_apply, A047382, Nat.add_sub_cancel]
  exact (hmain n).symm

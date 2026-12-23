import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n+1+4*floor(n/3)-1` -/
theorem A047354.P4008138113654777879.correct : A047354.P4008138113654777879.Spec := by
  intro n
  have hcos : ∀ (t : ℕ) (x : ℝ), Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih x]
  have hsin : ∀ (t : ℕ) (x : ℝ), Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) = (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih x]
  have hround : ∀ k : ℤ, 0 ≤ k → SequenceMachineLib.roundAway (k : ℝ) = k := by
    intro k hk
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast hk : (0 : ℝ) ≤ (k : ℝ))]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 3 * t := ⟨n / 3, by omega⟩
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := by exact_mod_cast Nat.zero_le t
    have hf : ⌊(((3 * t : ℕ) : ℚ) / 3)⌋ = (t : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith [ht0]
    have hangle : 2 * (((3 * t : ℕ) : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P4008138113654777879.a, A047354, P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hangle, hcos t, hsin t, hcos2, hsin2, hf]
    trans (7 * (t : ℤ))
    · push_cast
      ring
    · rw [← hround (7 * (t : ℤ)) (by omega)]
      congr 1
      push_cast
      linear_combination (-(2 / 9 : ℝ)) * hsqrt
  · obtain ⟨t, rfl⟩ : ∃ t, n = 3 * t + 1 := ⟨n / 3, by omega⟩
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := by exact_mod_cast Nat.zero_le t
    have hf : ⌊(((3 * t + 1 : ℕ) : ℚ) / 3)⌋ = (t : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith [ht0]
    have hangle : 2 * (((3 * t + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 + (t : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P4008138113654777879.a, A047354, P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hangle, hcos t, hsin t, hcos4, hsin4, hf]
    trans (7 * (t : ℤ) + 1)
    · push_cast
      ring
    · rw [← hround (7 * (t : ℤ) + 1) (by omega)]
      congr 1
      push_cast
      linear_combination (2 / 9 : ℝ) * hsqrt
  · obtain ⟨t, rfl⟩ : ∃ t, n = 3 * t + 2 := ⟨n / 3, by omega⟩
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := by exact_mod_cast Nat.zero_le t
    have hf : ⌊(((3 * t + 2 : ℕ) : ℚ) / 3)⌋ = (t : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨?_, ?_⟩ <;> linarith [ht0]
    have hangle : 2 * (((3 * t + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 0 + (((t + 1 : ℕ) : ℝ)) * (2 * Real.pi) := by
      push_cast
      ring
    simp only [P4008138113654777879.a, A047354, P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hangle, hcos (t + 1) (0 : ℝ), hsin (t + 1) (0 : ℝ), Real.cos_zero, Real.sin_zero, hf]
    trans (7 * (t : ℤ) + 2)
    · push_cast
      ring
    · rw [← hround (7 * (t : ℤ) + 2) (by omega)]
      congr 1
      push_cast
      ring

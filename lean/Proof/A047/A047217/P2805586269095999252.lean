import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n²-1)%3+1]` -/
theorem A047217.P2805586269095999252.correct : A047217.P2805586269095999252.Spec := by
  have hfmod : ∀ m : ℕ, 1 ≤ m → P2805586269095999252.f1 m = (((m ^ 2 - 1) % 3 : ℕ) : ℤ) + 1 := by
    intro m hm
    have hm2pos : 0 < m ^ 2 := pow_pos (show 0 < m by omega) 2
    have hm2 : 1 ≤ m ^ 2 := hm2pos
    have hcast : (((m ^ 2 - 1 : ℕ) : ℤ)) = (m ^ 2 : ℤ) - 1 := by
      rw [Nat.cast_sub hm2]
      push_cast
      ring
    simp only [P2805586269095999252.f1, SequenceMachineLib.memo_apply]
    rw [← hcast]
    have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := by norm_num
    rw [h3, ← Int.ofNat_tmod]
  have hf0 : ∀ k : ℕ, 1 ≤ k → P2805586269095999252.f1 (3 * k) = 3 := by
    intro k hk
    rw [hfmod (3 * k) (by omega)]
    have hk2 : 0 < k ^ 2 := pow_pos (show 0 < k by omega) 2
    have hsq : (3 * k) ^ 2 = 9 * (k ^ 2) := by ring
    rw [hsq]
    have hmod : (9 * (k ^ 2) - 1) % 3 = 2 := by omega
    rw [hmod]
    norm_num
  have hf1 : ∀ k : ℕ, P2805586269095999252.f1 (3 * k + 1) = 1 := by
    intro k
    rw [hfmod (3 * k + 1) (by omega)]
    have hsq : (3 * k + 1) ^ 2 = 9 * (k ^ 2) + 6 * k + 1 := by ring
    rw [hsq]
    have hmod : (9 * (k ^ 2) + 6 * k + 1 - 1) % 3 = 0 := by omega
    rw [hmod]
    norm_num
  have hf2 : ∀ k : ℕ, P2805586269095999252.f1 (3 * k + 2) = 1 := by
    intro k
    rw [hfmod (3 * k + 2) (by omega)]
    have hsq : (3 * k + 2) ^ 2 = 9 * (k ^ 2) + 12 * k + 4 := by ring
    rw [hsq]
    have hmod : (9 * (k ^ 2) + 12 * k + 4 - 1) % 3 = 0 := by omega
    rw [hmod]
    norm_num
  have hfloor : ∀ k r : ℕ, r < 3 → ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k r hr
    rw [Int.floor_eq_iff]
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr
    push_cast
    constructor <;> linarith
  have key : ∀ n : ℕ, P2805586269095999252.a n = (n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    intro n
    induction n with
    | zero =>
      norm_num [P2805586269095999252.a, P2805586269095999252.f1]
    | succ n ih =>
      have hsum : P2805586269095999252.a (n + 1) = P2805586269095999252.a n + P2805586269095999252.f1 (n + 1) := by
        simp only [P2805586269095999252.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
      rw [hsum, ih]
      have hmod3 : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by
        have hlt := Nat.mod_lt (n + 1) (show 0 < 3 by norm_num)
        omega
      rcases hmod3 with hc | hc | hc
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 3 * k := ⟨(n + 1) / 3, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hn : n = 3 * (k - 1) + 2 := by omega
        have hfm : P2805586269095999252.f1 (n + 1) = 3 := by
          rw [hk]
          exact hf0 k hk1
        have hflm : ⌊((n + 1 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hk]
          simpa using hfloor k 0 (by norm_num)
        have hfln : ⌊(n : ℚ) / 3⌋ = (k : ℤ) - 1 := by
          rw [hn]
          simpa [Nat.cast_sub hk1] using hfloor (k - 1) 2 (by norm_num)
        have hkZ : (n : ℤ) + 1 = 3 * (k : ℤ) := by exact_mod_cast hk
        rw [hfm, hflm, hfln]
        push_cast
        omega
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 3 * k + 1 := ⟨(n + 1) / 3, by omega⟩
        have hn : n = 3 * k := by omega
        have hfm : P2805586269095999252.f1 (n + 1) = 1 := by
          rw [hk]
          exact hf1 k
        have hflm : ⌊((n + 1 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hk]
          exact hfloor k 1 (by norm_num)
        have hfln : ⌊(n : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hn]
          simpa using hfloor k 0 (by norm_num)
        have hkZ : (n : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hn
        rw [hfm, hflm, hfln]
        push_cast
        omega
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = 3 * k + 2 := ⟨(n + 1) / 3, by omega⟩
        have hn : n = 3 * k + 1 := by omega
        have hfm : P2805586269095999252.f1 (n + 1) = 1 := by
          rw [hk]
          exact hf2 k
        have hflm : ⌊((n + 1 : ℕ) : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hk]
          exact hfloor k 2 (by norm_num)
        have hfln : ⌊(n : ℚ) / 3⌋ = (k : ℤ) := by
          rw [hn]
          exact hfloor k 1 (by norm_num)
        have hkZ : (n : ℤ) = 3 * (k : ℤ) + 1 := by exact_mod_cast hn
        rw [hfm, hflm, hfln]
        push_cast
        omega
  intro n
  simp only [A047217, P5680528817059073200.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact key n

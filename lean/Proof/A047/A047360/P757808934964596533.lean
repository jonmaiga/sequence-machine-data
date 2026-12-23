import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, ((1-n)%3)²)]` -/
theorem A047360.P757808934964596533.correct : A047360.P757808934964596533.Spec := by
  intro n
  have htmod_nat : ∀ m : ℕ, Int.tmod (m : ℤ) 3 = ((m % 3 : ℕ) : ℤ) := by
    intro m
    first
      | rfl
      | exact Int.natCast_tmod m 3
      | exact Int.ofNat_tmod m 3
      | simp [Int.tmod_eq_emod_of_nonneg]
  have hfloor_eq : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hnat : 3 * (m / 3) + m % 3 = m := by omega
    have hlt : m % 3 < 3 := by omega
    have hcast : (m : ℚ) = 3 * ((m / 3 : ℕ) : ℚ) + ((m % 3 : ℕ) : ℚ) := by
      exact_mod_cast hnat.symm
    rw [Int.floor_eq_iff]
    have hcastZ : (((m / 3 : ℕ) : ℤ) : ℚ) = ((m / 3 : ℕ) : ℚ) := by norm_cast
    rw [hcastZ]
    constructor
    · have h0 : (0 : ℚ) ≤ ((m % 3 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
      linarith
    · have hltQ : ((m % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hlt
      linarith
  have hf0 : P757808934964596533.f1 0 = 1 := by
    simp only [P757808934964596533.f1, SequenceMachineLib.memo_apply]
    decide
  have hf : ∀ k : ℕ, 0 < k → P757808934964596533.f1 k = if k % 3 = 0 then (5 : ℤ) else 1 := by
    intro k hk
    have ht : Int.tmod (1 - (k : ℤ)) 3 = -(((k - 1) % 3 : ℕ) : ℤ) := by
      have hkcast : (1 : ℤ) - (k : ℤ) = -(((k - 1 : ℕ)) : ℤ) := by
        rw [Nat.cast_sub (show 1 ≤ k by omega)]
        push_cast
        ring
      rw [hkcast]
      first | simp [htmod_nat] | omega
    have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hc with h | h | h
    · have htsq : (Int.tmod (1 - (k : ℤ)) 3) ^ 2 = 4 := by
        rw [ht, show (k - 1) % 3 = 2 by omega]
        norm_num
      simp only [P757808934964596533.f1, SequenceMachineLib.memo_apply]
      rw [htsq, if_pos h]
      decide
    · have htsq : (Int.tmod (1 - (k : ℤ)) 3) ^ 2 = 0 := by
        rw [ht, show (k - 1) % 3 = 0 by omega]
        norm_num
      simp only [P757808934964596533.f1, SequenceMachineLib.memo_apply]
      rw [htsq, if_neg (show ¬ k % 3 = 0 by omega)]
      decide
    · have htsq : (Int.tmod (1 - (k : ℤ)) 3) ^ 2 = 1 := by
        rw [ht, show (k - 1) % 3 = 1 by omega]
        norm_num
      simp only [P757808934964596533.f1, SequenceMachineLib.memo_apply]
      rw [htsq, if_neg (show ¬ k % 3 = 0 by omega)]
      decide
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P757808934964596533.f1 j) =
      4 * ⌊(m : ℚ) / 3⌋ + (m + 1 : ℤ) := by
    intro m
    induction m with
    | zero =>
        simp [Finset.sum_range_succ, hf0, hfloor_eq]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, hf (m + 1) (by omega), hfloor_eq (m + 1), hfloor_eq m]
        by_cases h0 : (m + 1) % 3 = 0
        · have hdiv : (m + 1) / 3 = m / 3 + 1 := by omega
          rw [hdiv, if_pos h0]
          push_cast
          ring
        · have hdiv : (m + 1) / 3 = m / 3 := by omega
          rw [hdiv, if_neg h0]
          push_cast
          ring
  simp only [P757808934964596533.a, A047360, P1163644791764173806.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hsum n

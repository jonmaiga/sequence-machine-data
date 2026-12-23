import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[((n-1)%3)%2+2]` -/
theorem A047282.P10848746994103112560.correct : A047282.P10848746994103112560.Spec := by
  have hmain : ∀ n : ℕ, P10848746994103112560.a n =
        (2 * ((n : ℤ) + 1) - 1 + ⌊(((n : ℚ) + 1) / 3)⌋) := by
    have htmod : ∀ m : ℕ, (m : ℤ).tmod 3 = ((m % 3 : ℕ) : ℤ) := by
      intro m
      solve
        | omega
        | simp
        | exact (Int.ofNat_tmod m 3).symm
        | exact (Int.natCast_tmod m 3).symm
        | simp [Int.tmod_eq_emod_of_nonneg, ← Int.ofNat_mod]
        | simp [Int.tmod_eq_emod_of_nonneg, ← Int.natCast_mod]
        | simp [← Int.emod_eq_tmod_of_nonneg, ← Int.ofNat_mod]
        | simp [← Int.emod_eq_tmod_of_nonneg, ← Int.natCast_mod]
        | simp only [← Int.ofNat_tmod]
        | simp only [← Int.natCast_tmod]
    intro n
    induction n with
    | zero =>
      have hf0 : P10848746994103112560.f1 0 = 1 := by
        simp only [P10848746994103112560.f1, SequenceMachineLib.memo_apply]
        decide
      have ha0 : P10848746994103112560.a 0 = P10848746994103112560.f1 0 := by
        simp only [P10848746994103112560.a, SequenceMachineLib.memo_apply]
        simp
      rw [ha0, hf0]
      norm_num
    | succ n ih =>
      have ha : P10848746994103112560.a (n + 1) =
          P10848746994103112560.a n + P10848746994103112560.f1 (n + 1) := by
        show (∑ j ∈ Finset.range (n + 1 + 1), P10848746994103112560.f1 j) =
          (∑ j ∈ Finset.range (n + 1), P10848746994103112560.f1 j) +
            P10848746994103112560.f1 (n + 1)
        rw [Finset.sum_range_succ]
      rw [ha, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have h1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
      rcases hn3 with h | h | h
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k := ⟨n / 3, by omega⟩
        have hf : P10848746994103112560.f1 (n + 1) = 2 := by
          simp only [P10848746994103112560.f1, SequenceMachineLib.memo_apply, h1, htmod, h]
          decide
        have hkq : (n : ℚ) = 3 * (k : ℚ) := by exact_mod_cast hk
        have hfn : ⌊(((n : ℚ) + 1) / 3)⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        have hfs : ⌊(((n : ℚ) + 1 + 1) / 3)⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        rw [hf, hfn, hfs]
        ring
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k + 1 := ⟨n / 3, by omega⟩
        have hf : P10848746994103112560.f1 (n + 1) = 3 := by
          simp only [P10848746994103112560.f1, SequenceMachineLib.memo_apply, h1, htmod, h]
          decide
        have hkq : (n : ℚ) = 3 * (k : ℚ) + 1 := by exact_mod_cast hk
        have hfn : ⌊(((n : ℚ) + 1) / 3)⌋ = (k : ℤ) := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        have hfs : ⌊(((n : ℚ) + 1 + 1) / 3)⌋ = (k : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        rw [hf, hfn, hfs]
        ring
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 3 * k + 2 := ⟨n / 3, by omega⟩
        have hf : P10848746994103112560.f1 (n + 1) = 2 := by
          simp only [P10848746994103112560.f1, SequenceMachineLib.memo_apply, h1, htmod, h]
          decide
        have hkq : (n : ℚ) = 3 * (k : ℚ) + 2 := by exact_mod_cast hk
        have hfn : ⌊(((n : ℚ) + 1) / 3)⌋ = (k : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        have hfs : ⌊(((n : ℚ) + 1 + 1) / 3)⌋ = (k : ℤ) + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨by linarith, by linarith⟩
        rw [hf, hfn, hfs]
        ring
  intro n
  rw [hmain n]
  have hn : n + 1 - 1 = n := by omega
  simp only [A047282, P12566216436458773350.a, SequenceMachineLib.memo_apply, hn] <;> push_cast <;> ring

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n²%8)%3]+n` -/
theorem A047293.P1202943553513812663.correct : A047293.P1202943553513812663.Spec := by
  unfold P1202943553513812663.Spec
  intro n
  have hf4 : ∀ k r : ℕ, r < 4 →
      P1202943553513812663.f1 (4 * k + r) = if r = 0 then 0 else 1 := by
    intro k r hr
    have e : (4 * k + r) ^ 2 = r ^ 2 + 8 * (2 * k ^ 2 + r * k) := by ring
    have h8 : (4 * k + r) ^ 2 % 8 = r ^ 2 % 8 := by
      rw [e]
      omega
    simp only [P1202943553513812663.f1, SequenceMachineLib.memo_apply]
    rw [h8]
    interval_cases r <;> decide
  have hf : ∀ j : ℕ, P1202943553513812663.f1 j = if j % 4 = 0 then 0 else 1 := by
    intro j
    have hj : j = 4 * (j / 4) + j % 4 := by omega
    have h := hf4 (j / 4) (j % 4) (Nat.mod_lt j (by norm_num))
    rw [← hj] at h
    exact h
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P1202943553513812663.f1 j) = m - m / 4 := by
    intro m
    induction m with
    | zero => simp [hf]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf (m + 1)]
      split_ifs with h <;> omega
  have ha_formula : ∀ m : ℕ, P1202943553513812663.a m = 2 * m - m / 4 := by
    intro m
    have ham : P1202943553513812663.a m =
        (∑ j ∈ Finset.range (m + 1), P1202943553513812663.f1 j) + m := by
      simp only [P1202943553513812663.a, SequenceMachineLib.memo_apply]
    rw [ham, hsum m]
    omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), by omega⟩
  have hA : A047293 (4 * q + r + 1) =
      ⌊(⌈(7 * ((4 * q + r : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ := by
    simp only [A047293, A047293.P14738419033984554259.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  interval_cases r
  · have hceil : ⌈(7 * ((4 * q + 0 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊(⌈(7 * ((4 * q + 0 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ = 7 * (q : ℤ) := by
      rw [hceil, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hnat : 2 * (4 * q + 0) - (4 * q + 0) / 4 = 7 * q := by omega
    rw [hA, hfloor, ha_formula (4 * q + 0)]
    exact_mod_cast hnat
  · have hceil : ⌈(7 * ((4 * q + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊(⌈(7 * ((4 * q + 1 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ = 7 * (q : ℤ) + 2 := by
      rw [hceil, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hnat : 2 * (4 * q + 1) - (4 * q + 1) / 4 = 7 * q + 2 := by omega
    rw [hA, hfloor, ha_formula (4 * q + 1)]
    exact_mod_cast hnat
  · have hceil : ⌈(7 * ((4 * q + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 8 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊(⌈(7 * ((4 * q + 2 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ = 7 * (q : ℤ) + 4 := by
      rw [hceil, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hnat : 2 * (4 * q + 2) - (4 * q + 2) / 4 = 7 * q + 4 := by omega
    rw [hA, hfloor, ha_formula (4 * q + 2)]
    exact_mod_cast hnat
  · have hceil : ⌈(7 * ((4 * q + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 12 := by
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hfloor : ⌊(⌈(7 * ((4 * q + 3 : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ = 7 * (q : ℤ) + 6 := by
      rw [hceil, Int.floor_eq_iff]
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have hnat : 2 * (4 * q + 3) - (4 * q + 3) / 4 = 7 * q + 6 := by omega
    rw [hA, hfloor, ha_formula (4 * q + 3)]
    exact_mod_cast hnat

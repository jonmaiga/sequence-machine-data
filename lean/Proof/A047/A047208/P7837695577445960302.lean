import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(5/3*ceil(3*n/2))` -/
theorem A047208.P7837695577445960302.correct : A047208.P7837695577445960302.Spec := by
  have hb0 : A047208.P14497428806713299572.a 0 = 0 := by
    unfold A047208.P14497428806713299572.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb1 : A047208.P14497428806713299572.a 1 = 4 := by
    unfold A047208.P14497428806713299572.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    simp
  have hb2 : ∀ m : ℕ, A047208.P14497428806713299572.a (m + 2) =
      A047208.P14497428806713299572.a m + 5 := by
    intro m
    unfold A047208.P14497428806713299572.a
    have hlen : ([0, 4] : List ℕ).length ≤ m + 2 := by
      show 2 ≤ m + 2
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp
  have hceil_add : ∀ (x : ℚ) (z : ℤ), ⌈x + (z : ℚ)⌉ = ⌈x⌉ + z := by
    intro x z
    apply le_antisymm
    · rw [Int.ceil_le]
      have h := Int.le_ceil x
      push_cast
      linarith
    · have h2 : x ≤ ((⌈x + (z : ℚ)⌉ - z : ℤ) : ℚ) := by
        have h := Int.le_ceil (x + (z : ℚ))
        push_cast
        linarith
      have h3 : ⌈x⌉ ≤ ⌈x + (z : ℚ)⌉ - z := Int.ceil_le.mpr h2
      omega
  have hceil2 : ∀ m : ℕ,
      ⌈(5 : ℚ) / 3 * (⌈(3 * ((m + 2 : ℕ) : ℚ)) / 2⌉ : ℚ)⌉ =
        ⌈(5 : ℚ) / 3 * (⌈(3 * (m : ℚ)) / 2⌉ : ℚ)⌉ + 5 := by
    intro m
    have h1 : ⌈(3 * ((m + 2 : ℕ) : ℚ)) / 2⌉ = ⌈(3 * (m : ℚ)) / 2⌉ + 3 := by
      have heq : (3 * ((m + 2 : ℕ) : ℚ)) / 2 =
          (3 * (m : ℚ)) / 2 + ((3 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [heq, hceil_add]
    have heq2 : (5 : ℚ) / 3 * (((⌈(3 * (m : ℚ)) / 2⌉ + 3 : ℤ) : ℚ)) =
        (5 : ℚ) / 3 * ((⌈(3 * (m : ℚ)) / 2⌉ : ℤ) : ℚ) + ((5 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [h1, heq2, hceil_add]
  intro n
  induction n using Nat.strong_induction_on
  rename_i n IH
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [P7837695577445960302.a, A047208, SequenceMachineLib.memo_apply, hb0]
  by_cases hn1 : n = 1
  · subst hn1
    norm_num [P7837695577445960302.a, A047208, SequenceMachineLib.memo_apply, hb1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hIH := IH m (by omega)
  simp only [P7837695577445960302.a, A047208, SequenceMachineLib.memo_apply] at hIH ⊢
  simp only [Nat.add_sub_cancel] at hIH ⊢
  rw [hceil2 m, hb2 m]
  push_cast
  rw [hIH]

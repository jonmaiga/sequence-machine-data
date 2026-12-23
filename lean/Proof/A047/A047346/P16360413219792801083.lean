import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-and(1, n)]-3` -/
theorem A047346.P16360413219792801083.correct : A047346.P16360413219792801083.Spec := by
  unfold P16360413219792801083.Spec
  intro n
  have hland_even : ∀ k, Nat.land 1 (2 * k) = 0 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp
  have hland_odd : ∀ k, Nat.land 1 (2 * k + 1) = 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i <;> simp
  have hf_even : ∀ k, P16360413219792801083.f1 (2 * k) = 4 := by
    intro k
    simp [P16360413219792801083.f1, hland_even k]
  have hf_odd : ∀ k, P16360413219792801083.f1 (2 * k + 1) = 3 := by
    intro k
    simp [P16360413219792801083.f1, hland_odd k]
  have hf_even2 : ∀ k, P16360413219792801083.f1 (2 * k + 2) = 4 := by
    intro k
    have h := hf_even (k + 1)
    rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
  have hf_even_mid : ∀ k, P16360413219792801083.f1 (2 * k + 1 + 1) = 4 := by
    intro k
    have h := hf_even (k + 1)
    rwa [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h
  have hf_odd_mid : ∀ k, P16360413219792801083.f1 (2 * k + 1 + 2) = 3 := by
    intro k
    have h := hf_odd (k + 1)
    rwa [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] at h
  have ha_eq : ∀ n, P16360413219792801083.a n =
      (∑ j ∈ Finset.range (n + 1), P16360413219792801083.f1 j) - 3 := by
    intro n
    simp [P16360413219792801083.a]
  have ha_step : ∀ n, P16360413219792801083.a (n + 1) =
      P16360413219792801083.a n + P16360413219792801083.f1 (n + 1) := by
    intro n
    rw [ha_eq (n + 1), ha_eq n, Finset.sum_range_succ]
    ring
  have ha2 : ∀ n, P16360413219792801083.a (n + 2) =
      P16360413219792801083.a n + P16360413219792801083.f1 (n + 1) +
        P16360413219792801083.f1 (n + 2) := by
    intro n
    calc P16360413219792801083.a (n + 2) =
          P16360413219792801083.a (n + 1) + P16360413219792801083.f1 (n + 2) :=
        ha_step (n + 1)
      _ = P16360413219792801083.a n + P16360413219792801083.f1 (n + 1) +
            P16360413219792801083.f1 (n + 2) := by
          rw [ha_step n]
  have hpair : ∀ k, P16360413219792801083.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P16360413219792801083.a (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · rw [ha_eq (2 * 0)]
        simp [P16360413219792801083.f1]
      · rw [ha_eq (2 * 0 + 1)]
        simp [Finset.sum_range_succ, P16360413219792801083.f1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · show P16360413219792801083.a (2 * k + 2) =
          7 * (((k + 1 : ℕ) : ℤ)) + 1
        rw [ha2 (2 * k), hf_odd k, hf_even2 k, ih1]
        push_cast
        ring
      · show P16360413219792801083.a (2 * k + 1 + 2) =
          7 * (((k + 1 : ℕ) : ℤ)) + 4
        rw [ha2 (2 * k + 1), hf_even_mid k, hf_odd_mid k, ih2]
        push_cast
        ring
  have hR1 : ∀ k, A047346 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    simp only [A047346, P15338646507102872476.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hR2 : ∀ k, A047346 (2 * k + 1 + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    simp only [A047346, P15338646507102872476.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [(hpair k).1, hR1 k]
  · rw [(hpair k).2, hR2 k]

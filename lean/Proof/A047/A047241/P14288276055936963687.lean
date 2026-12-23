import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2*a(∑[(-1)^n])]` with `a(0)=1` -/
theorem A047241.P14288276055936963687.correct : A047241.P14288276055936963687.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P14288276055936963687.f2 j = (-1 : ℤ) ^ j := by
    intro j
    simp only [P14288276055936963687.f2, SequenceMachineLib.memo_apply]
  have hf0 : P14288276055936963687.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n f1 => 2 * f1 (∑ j ∈ Finset.range (n + 1), P14288276055936963687.f2 j).toNat)
      (n := 0) (by decide)
    simpa [P14288276055936963687.f1] using h
  have hb0 : P5476610723129142598.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by decide)
    simpa [P5476610723129142598.a] using h
  have hb_step : ∀ n : ℕ, 1 ≤ n →
      P5476610723129142598.a n = (6 * (n + 1) : ℤ) - P5476610723129142598.a (n - 1) - 8 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n) (by simpa using hn)
    simpa [P5476610723129142598.a, hlt] using h
  have hf_step_arg : ∀ n : ℕ, 1 ≤ n →
      (∑ j ∈ Finset.range (n + 1), P14288276055936963687.f2 j).toNat < n →
      P14288276055936963687.f1 n =
        2 * P14288276055936963687.f1 (∑ j ∈ Finset.range (n + 1), P14288276055936963687.f2 j).toNat := by
    intro n hn hlt
    have h := SequenceMachineLib.rec_of_le [1]
      (fun n f1 => 2 * f1 (∑ j ∈ Finset.range (n + 1), P14288276055936963687.f2 j).toNat)
      (n := n) (by simpa using hn)
    simpa [P14288276055936963687.f1, hlt] using h
  have hpe : ∀ m : ℕ, P14288276055936963687.f2 (2 * m + 2) = 1 := by
    intro m
    rw [hf2, show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]
    simp
  have hpo : ∀ m : ℕ, P14288276055936963687.f2 (2 * m + 1) = -1 := by
    intro m
    rw [hf2, pow_succ, pow_mul]
    simp
  have hS : ∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m + 1), P14288276055936963687.f2 j) = 1 ∧
      (∑ j ∈ Finset.range (2 * m + 2), P14288276055936963687.f2 j) = 0 := by
    intro m
    induction m with
    | zero =>
      constructor <;> simp [hf2, Finset.sum_range_succ]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h1 : (∑ j ∈ Finset.range (2 * (m + 1) + 1), P14288276055936963687.f2 j) = 1 := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ, ih2, hpe m]
        norm_num
      have h2 : (∑ j ∈ Finset.range (2 * (m + 1) + 2), P14288276055936963687.f2 j) = 0 := by
        rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by ring, Finset.sum_range_succ, h1, hpo (m + 1)]
        norm_num
      exact ⟨h1, h2⟩
  have hf1 : P14288276055936963687.f1 1 = 2 := by
    have harg : (∑ j ∈ Finset.range (1 + 1), P14288276055936963687.f2 j).toNat = 0 := by
      rw [show 1 + 1 = 2 * 0 + 2 by ring, (hS 0).2]
      simp
    have h := hf_step_arg 1 (by omega) (by rw [harg]; omega)
    rw [harg, hf0] at h
    omega
  have hf_odd : ∀ m : ℕ, P14288276055936963687.f1 (2 * m + 1) = 2 := by
    intro m
    have hsum : (∑ j ∈ Finset.range ((2 * m + 1) + 1), P14288276055936963687.f2 j) = 0 := by
      rw [show (2 * m + 1) + 1 = 2 * m + 2 by ring]
      exact (hS m).2
    have harg : (∑ j ∈ Finset.range ((2 * m + 1) + 1), P14288276055936963687.f2 j).toNat = 0 := by
      rw [hsum]
      simp
    have h := hf_step_arg (2 * m + 1) (by omega) (by rw [harg]; omega)
    rw [harg, hf0] at h
    omega
  have hf_even_next : ∀ m : ℕ, P14288276055936963687.f1 (2 * m + 2) = 4 := by
    intro m
    have hsum : (∑ j ∈ Finset.range ((2 * m + 2) + 1), P14288276055936963687.f2 j) = 1 := by
      rw [show (2 * m + 2) + 1 = 2 * (m + 1) + 1 by ring]
      exact (hS (m + 1)).1
    have harg : (∑ j ∈ Finset.range ((2 * m + 2) + 1), P14288276055936963687.f2 j).toNat = 1 := by
      rw [hsum]
      simp
    have h := hf_step_arg (2 * m + 2) (by omega) (by rw [harg]; omega)
    rw [harg, hf1] at h
    omega
  have ha_succ : ∀ k : ℕ,
      P14288276055936963687.a (k + 1) = P14288276055936963687.a k + P14288276055936963687.f1 (k + 1) := by
    intro k
    simp only [P14288276055936963687.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P14288276055936963687.a 0 = 1 := by
    simp [P14288276055936963687.a, hf0]
  have ha1 : P14288276055936963687.a 1 = 3 := by
    have h := ha_succ 0
    simp only [zero_add] at h
    rw [ha0, hf1] at h
    omega
  have ha_pair : ∀ m : ℕ,
      P14288276055936963687.a (2 * m) = 6 * m + 1 ∧
      P14288276055936963687.a (2 * m + 1) = 6 * m + 3 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using ha0
      · simpa using ha1
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have ha_even_next : P14288276055936963687.a (2 * m + 2) = 6 * (m + 1) + 1 := by
        have h := ha_succ (2 * m + 1)
        rw [show (2 * m + 1) + 1 = 2 * m + 2 by ring, ih2, hf_even_next m] at h
        rw [h]
        ring
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 2 by ring]
        exact ha_even_next
      · rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, ha_succ (2 * m + 2),
          show (2 * m + 2) + 1 = 2 * (m + 1) + 1 by ring, hf_odd (m + 1), ha_even_next]
  have hb1 : P5476610723129142598.a 1 = 3 := by
    have h := hb_step 1 (by omega)
    norm_num [hb0] at h
    exact h
  have hb_pair : ∀ m : ℕ,
      P5476610723129142598.a (2 * m) = 6 * (m : ℤ) + 1 ∧
      P5476610723129142598.a (2 * m + 1) = 6 * (m : ℤ) + 3 := by
    intro m
    induction m with
    | zero =>
      constructor <;> simp [hb0, hb1]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hb_even_next : P5476610723129142598.a (2 * m + 2) = 6 * ((m + 1 : ℕ) : ℤ) + 1 := by
        have h := hb_step (2 * m + 2) (by omega)
        rw [show (2 * m + 2) - 1 = 2 * m + 1 by omega, ih2] at h
        rw [h]
        push_cast <;> ring
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 2 by ring]
        exact hb_even_next
      · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
        have h := hb_step (2 * m + 3) (by omega)
        rw [show (2 * m + 3) - 1 = 2 * m + 2 by omega, hb_even_next] at h
        rw [h]
        push_cast <;> ring
  have hR : A047241 (n + 1) = P5476610723129142598.a n := by
    have hsub : n + 1 - 1 = n := by omega
    simp [A047241, hsub]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [hR, show m + m = 2 * m by ring, (ha_pair m).1, (hb_pair m).1]
    push_cast <;> ring
  · rw [hR, (ha_pair m).2, (hb_pair m).2]
    push_cast <;> ring

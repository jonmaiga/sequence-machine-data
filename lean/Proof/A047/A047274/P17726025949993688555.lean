import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(6^((n-1)%2))]` -/
theorem A047274.P17726025949993688555.correct : A047274.P17726025949993688555.Spec := by
  intro n
  have hf_tmod : ∀ m : ℕ, 1 ≤ m →
      Int.tmod ((m : ℤ) - 1) 2 = (((m - 1) % 2 : ℕ) : ℤ) := by
    intro m hm
    have hcast : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hcast]
    first
      | rfl
      | simp
      | omega
  have hf_pos_zero : ∀ m : ℕ, 1 ≤ m → (m - 1) % 2 = 0 →
      P17726025949993688555.f1 m = 1 := by
    intro m hm hmod
    simp only [P17726025949993688555.f1, SequenceMachineLib.memo_apply]
    rw [hf_tmod m hm, hmod]
    simp only [Nat.cast_zero]
    rw [Int.floor_eq_iff]
    norm_num
  have hf_pos_one : ∀ m : ℕ, 1 ≤ m → (m - 1) % 2 = 1 →
      P17726025949993688555.f1 m = 6 := by
    intro m hm hmod
    simp only [P17726025949993688555.f1, SequenceMachineLib.memo_apply]
    rw [hf_tmod m hm, hmod]
    simp only [Nat.cast_one]
    rw [Int.floor_eq_iff]
    norm_num
  have hf0 : P17726025949993688555.f1 0 = 0 := by
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 2 = -1 := by decide
    simp only [P17726025949993688555.f1, SequenceMachineLib.memo_apply]
    rw [ht, Int.floor_eq_iff]
    norm_num
  have hf1val : P17726025949993688555.f1 1 = 1 :=
    hf_pos_zero 1 (by omega) (by decide)
  have hf_pair : ∀ n : ℕ,
      P17726025949993688555.f1 (n + 1) + P17726025949993688555.f1 (n + 2) = 7 := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : P17726025949993688555.f1 (n + 1) = 1 :=
        hf_pos_zero (n + 1) (by omega) (by omega)
      have h2 : P17726025949993688555.f1 (n + 2) = 6 :=
        hf_pos_one (n + 2) (by omega) (by omega)
      omega
    · have h1 : P17726025949993688555.f1 (n + 1) = 6 :=
        hf_pos_one (n + 1) (by omega) (by omega)
      have h2 : P17726025949993688555.f1 (n + 2) = 1 :=
        hf_pos_zero (n + 2) (by omega) (by omega)
      omega
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    simp only [A047274.P7752692210425031981.a]
    have hlen : (0 : ℕ) < ([0] : List ℤ).length := by
      show 0 < 1
      omega
    rw [SequenceMachineLib.rec_of_lt _ _ hlen]
    simp
  have hB_succ : ∀ k : ℕ, A047274.P7752692210425031981.a (k + 1) =
      7 * (k : ℤ) + 1 - A047274.P7752692210425031981.a k := by
    intro k
    simp only [A047274.P7752692210425031981.a]
    have hlen : ([0] : List ℤ).length ≤ k + 1 := by
      show 1 ≤ k + 1
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [Nat.add_sub_cancel]
    rw [if_pos (show k < k + 1 by omega)]
    push_cast
    ring
  have hB1 : A047274.P7752692210425031981.a 1 = 1 := by
    have h := hB_succ 0
    rw [hB0] at h
    simpa using h
  have hB_two : ∀ k : ℕ, A047274.P7752692210425031981.a (k + 2) =
      A047274.P7752692210425031981.a k + 7 := by
    intro k
    have h1 := hB_succ (k + 1)
    have h0 := hB_succ k
    have hk : k + 2 = k + 1 + 1 := by omega
    rw [hk, h1, h0]
    push_cast
    ring
  have ha_def : ∀ n : ℕ, P17726025949993688555.a n =
      ∑ j ∈ Finset.range (n + 1), P17726025949993688555.f1 j := by
    intro n
    simp [P17726025949993688555.a]
  have ha0 : P17726025949993688555.a 0 = 0 := by
    rw [ha_def 0]
    simp [hf0]
  have ha1 : P17726025949993688555.a 1 = 1 := by
    rw [ha_def 1]
    simp [Finset.sum_range_succ, hf0, hf1val]
  have ha_two : ∀ k : ℕ, P17726025949993688555.a (k + 2) =
      P17726025949993688555.a k + 7 := by
    intro k
    have hstep : ∑ j ∈ Finset.range (k + 2 + 1), P17726025949993688555.f1 j =
        ∑ j ∈ Finset.range (k + 1), P17726025949993688555.f1 j +
          P17726025949993688555.f1 (k + 1) + P17726025949993688555.f1 (k + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hp := hf_pair k
    rw [ha_def (k + 2), ha_def k, hstep]
    omega
  have hpair : ∀ n : ℕ,
      P17726025949993688555.a n = A047274.P7752692210425031981.a n ∧
      P17726025949993688555.a (n + 1) =
        A047274.P7752692210425031981.a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨ha0.trans hB0.symm, ha1.trans hB1.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hk : k + 1 + 1 = k + 2 := by omega
      rw [hk, ha_two k, hB_two k, ih.1]
  have hA : ∀ m : ℕ, A047274 (m + 1) =
      A047274.P7752692210425031981.a m := by
    intro m
    simp [A047274]
  rw [hA n]
  exact (hpair n).1

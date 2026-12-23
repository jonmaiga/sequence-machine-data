import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[1+lcm(6, n)]` -/
theorem A047248.P11005202614035991202.correct : A047248.P11005202614035991202.Spec := by
  classical
  intro n
  have hf : ∀ j, P11005202614035991202.f1 j = 1 + Nat.lcm 6 j := by
    intro j
    simp [P11005202614035991202.f1]
  have hiff : ∀ x : ℕ, (∀ j, P11005202614035991202.f1 j ≠ x) ↔ x % 6 ≠ 1 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x - 1)
      have h6dvd : 6 ∣ x - 1 := ⟨(x - 1) / 6, by omega⟩
      have hlcm : Nat.lcm 6 (x - 1) = x - 1 :=
        Nat.dvd_antisymm (Nat.lcm_dvd h6dvd dvd_rfl) (Nat.dvd_lcm_right 6 (x - 1))
      rw [hf (x - 1), hlcm]
      omega
    · intro hx j hj
      rw [hf j] at hj
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_left 6 j
      apply hx
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P11005202614035991202.f1 j ≠ x) m = m - (m + 4) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 1
      · have hp : ¬ (∀ j, P11005202614035991202.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P11005202614035991202.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P11005202614035991202.f1 j ≠ (n + (n + 4) / 5) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P11005202614035991202.f1 j ≠ x) (n + (n + 4) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P11005202614035991202.f1 j ≠ x) n = n + (n + 4) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11005202614035991202.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P11005202614035991202.a n = n + (n + 4) / 5 := by
    simp only [P11005202614035991202.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    simp
  have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hB : ∀ k : ℕ, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k = ((k + (k + 4) / 5 : ℕ) : ℤ) := by
    have key : ∀ N k : ℕ, k < N → SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k = ((k + (k + 4) / 5 : ℕ) : ℤ) := by
      intro N
      induction N with
      | zero =>
        intro k hk
        exact (Nat.not_lt_zero k hk).elim
      | succ N ihN =>
        intro k hk
        by_cases hk6 : k < 6
        · interval_cases k <;> simp [hb0, hb1, hb2, hb3, hb4, hb5]
        · have hk6' : 6 ≤ k := by omega
          have hrec : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k =
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 1) +
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 5) -
              SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k - 6) := by
            rw [SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k (by simp; omega) (by simp; omega)]
            simp [Finset.sum_range_succ] <;> ring
          rw [hrec, ihN (k - 1) (by omega), ihN (k - 5) (by omega), ihN (k - 6) (by omega)]
          omega
    intro k
    exact key (k + 1) k (by omega)
  have hA : A047248 (n + 1) = ((n + (n + 4) / 5 : ℕ) : ℤ) := by
    have h := hB n
    simpa [A047248, P18055925771588462977.a] using h
  have ha_int : (P11005202614035991202.a n : ℤ) = ((n + (n + 4) / 5 : ℕ) : ℤ) := by
    rw [ha]
  rw [ha_int, hA]

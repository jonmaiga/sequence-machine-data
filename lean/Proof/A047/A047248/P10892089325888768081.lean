import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[1-n%6+n]` -/
theorem A047248.P10892089325888768081.correct : A047248.P10892089325888768081.Spec := by
  classical
  intro n
  have hf : ∀ j, P10892089325888768081.f1 j = 1 - (((j % 6 : ℕ)) : ℤ) + (j : ℤ) := by
    intro j
    simp [P10892089325888768081.f1]
  have hiff : ∀ x : ℕ, (∀ j, P10892089325888768081.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 1 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf x, hmod]
      norm_num
    · intro hx j hj
      rw [hf j] at hj
      apply hx
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P10892089325888768081.f1 j ≠ (x : ℤ)) m = m - (m + 4) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 1
      · have hp : ¬ (∀ j, P10892089325888768081.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P10892089325888768081.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P10892089325888768081.f1 j ≠ (((n + (n + 4) / 5 : ℕ)) : ℤ) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P10892089325888768081.f1 j ≠ (x : ℤ)) (n + (n + 4) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P10892089325888768081.f1 j ≠ (x : ℤ)) n = n + (n + 4) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P10892089325888768081.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P10892089325888768081.a n = n + (n + 4) / 5 := by
    simp only [P10892089325888768081.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have h0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have h1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0]
  have h2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, h1]
  have h3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, h1, h2]
  have h4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3]
  have h5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, h1, h2, h3, h4]
  have hRHS_aux : ∀ k : ℕ, ∀ m : ℕ, m ≤ k →
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
        (((m + (m + 4) / 5 : ℕ)) : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      interval_cases m <;> norm_num [h0]
    | succ k ihk =>
      intro m hm
      by_cases hlt : m < 6
      · interval_cases m <;> norm_num [h0, h1, h2, h3, h4, h5]
      · have hrec : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
            SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) +
            SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) -
            SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
          rw [SequenceMachineLib.ogf_eq_lags _ _ m (by show 6 ≤ m; omega) (by show 7 ≤ m + 1; omega)]
          norm_num [Finset.sum_range_succ] <;> ring
        rw [hrec, ihk (m - 1) (by omega), ihk (m - 5) (by omega), ihk (m - 6) (by omega)]
        have hnat : (m + (m + 4) / 5) + ((m - 6) + ((m - 6) + 4) / 5) =
            ((m - 1) + ((m - 1) + 4) / 5) + ((m - 5) + ((m - 5) + 4) / 5) := by omega
        have hcast : (((m + (m + 4) / 5 : ℕ)) : ℤ) + ((((m - 6) + ((m - 6) + 4) / 5 : ℕ)) : ℤ) =
            ((((m - 1) + ((m - 1) + 4) / 5 : ℕ)) : ℤ) + ((((m - 5) + ((m - 5) + 4) / 5 : ℕ)) : ℤ) := by
          exact_mod_cast hnat
        linarith
  have hRHS : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
      (((n + (n + 4) / 5 : ℕ)) : ℤ) := hRHS_aux n n le_rfl
  rw [ha]
  simp only [A047248, A047248.P18055925771588462977.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact hRHS.symm

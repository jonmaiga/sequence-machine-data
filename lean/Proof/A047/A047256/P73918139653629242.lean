import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(6, n)-2]` -/
theorem A047256.P73918139653629242.correct : A047256.P73918139653629242.Spec := by
  classical
  intro n
  have hf : ∀ j, P73918139653629242.f1 j = (Nat.lcm 6 j : ℤ) - 2 := by
    intro j
    simp [P73918139653629242.f1]
  have hiff : ∀ x : ℕ, (∀ j, P73918139653629242.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x + 2)
      have hdvd : 6 ∣ x + 2 := ⟨(x + 2) / 6, by omega⟩
      have hlcm : Nat.lcm 6 (x + 2) = x + 2 :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right 6 (x + 2))
      rw [hf (x + 2), hlcm]
      push_cast
      ring
    · intro hx j hj
      rw [hf j] at hj
      have hnat : Nat.lcm 6 j = x + 2 := by
        have hInt : ((Nat.lcm 6 j : ℕ) : ℤ) = ((x + 2 : ℕ) : ℤ) := by
          push_cast
          omega
        exact_mod_cast hInt
      have hdvd : 6 ∣ x + 2 := by
        rw [← hnat]
        exact Nat.dvd_lcm_left 6 j
      obtain ⟨k, hk⟩ := hdvd
      exact hx (by omega)
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P73918139653629242.f1 j ≠ (x : ℤ)) m = m - (m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 4
      · have hp : ¬ (∀ j, P73918139653629242.f1 j ≠ (m : ℤ)) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P73918139653629242.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P73918139653629242.f1 j ≠ ((n + (n + 1) / 5 : ℕ) : ℤ) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P73918139653629242.f1 j ≠ (x : ℤ)) (n + (n + 1) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P73918139653629242.f1 j ≠ (x : ℤ)) n = n + (n + 1) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P73918139653629242.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P73918139653629242.a n = n + (n + 1) / 5 := by
    simp only [P73918139653629242.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : ((n + 1) / 5 : ℕ) * 5 ≤ n + 1 := by omega
    have h2 : n + 1 < (((n + 1) / 5 : ℕ) + 1) * 5 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h2
  have hRHS : A047256 (n + 1) = ((n + (n + 1) / 5 : ℕ) : ℤ) := by
    simp only [A047256, P10615447941484584023.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor]
    push_cast
    ring
  rw [ha, hRHS]

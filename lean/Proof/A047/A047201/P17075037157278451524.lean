import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(5, n)]` -/
theorem A047201.P17075037157278451524.correct : A047201.P17075037157278451524.Spec := by
  classical
  intro n
  have hf : ∀ j, P17075037157278451524.f1 j = Nat.lcm 5 j := by
    intro j
    simp [P17075037157278451524.f1]
  have hiff : ∀ x : ℕ, (∀ j, P17075037157278451524.f1 j ≠ x) ↔ x % 5 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      have h5dvd : 5 ∣ x := ⟨x / 5, by omega⟩
      have hlcm : Nat.lcm 5 x = x :=
        Nat.dvd_antisymm (Nat.lcm_dvd h5dvd dvd_rfl) (Nat.dvd_lcm_right 5 x)
      simp [hf x, hlcm]
    · intro hx j hj
      rw [hf j] at hj
      have hdvd : 5 ∣ x := by
        rw [← hj]
        exact Nat.dvd_lcm_left 5 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P17075037157278451524.f1 j ≠ x) m = m - (m + 4) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 0
      · have hp : ¬ (∀ j, P17075037157278451524.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P17075037157278451524.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P17075037157278451524.f1 j ≠ (n + (n + 4) / 4) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P17075037157278451524.f1 j ≠ x) (n + (n + 4) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P17075037157278451524.f1 j ≠ x) n = n + (n + 4) / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P17075037157278451524.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P17075037157278451524.a n = n + (n + 4) / 4 := by
    simp only [P17075037157278451524.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) + 4) / 4⌋ = (((n + 4) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : ((n + 4) / 4 : ℕ) * 4 ≤ n + 4 := by omega
    have h2 : n + 4 < (((n + 4) / 4 : ℕ) + 1) * 4 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      exact_mod_cast h2
  have hA : A047201 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 4) / 4⌋ := rfl
  have hRHS : A047201 (n + 1) = ((n + (n + 4) / 4 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    simp only [Nat.cast_add]
  rw [ha, hRHS]

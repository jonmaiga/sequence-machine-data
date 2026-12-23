import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)-1]+n` -/
theorem A047215.P5980992124802325247.correct : A047215.P5980992124802325247.Spec := by
  classical
  intro n
  have hf : ∀ j, P5980992124802325247.f1 j = (Nat.lcm 3 j : ℤ) - 1 := by
    intro j
    simp [P5980992124802325247.f1]
  have hiff : ∀ x : ℕ, (∀ j, P5980992124802325247.f1 j ≠ (x : ℤ)) ↔ x % 3 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x + 1)
      have h3dvd : 3 ∣ x + 1 := ⟨x / 3 + 1, by omega⟩
      have hlcm : Nat.lcm 3 (x + 1) = x + 1 :=
        Nat.dvd_antisymm (Nat.lcm_dvd h3dvd dvd_rfl) (Nat.dvd_lcm_right 3 (x + 1))
      rw [hf (x + 1), hlcm]
      push_cast
      ring
    · intro hx j hj
      rw [hf j] at hj
      have hlcm : Nat.lcm 3 j = x + 1 := by
        have h2 : (Nat.lcm 3 j : ℤ) = ((x + 1 : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast h2
      have hdvd : 3 ∣ x + 1 := by
        rw [← hlcm]
        exact Nat.dvd_lcm_left 3 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5980992124802325247.f1 j ≠ (x : ℤ)) m = m - m / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 3 = 2
      · have hp : ¬ (∀ j, P5980992124802325247.f1 j ≠ (m : ℤ)) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5980992124802325247.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P5980992124802325247.f1 j ≠ ((n + n / 2 : ℕ) : ℤ) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P5980992124802325247.f1 j ≠ (x : ℤ)) (n + n / 2) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P5980992124802325247.f1 j ≠ (x : ℤ)) n = n + n / 2 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5980992124802325247.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P5980992124802325247.a n = n + n / 2 + n := by
    simp only [P5980992124802325247.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
  have hfloor : ⌊(5 * (n : ℚ)) / 2⌋ = ((n + n / 2 + n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (n + n / 2 + n) * 2 ≤ 5 * n := by omega
    have h2 : 5 * n < ((n + n / 2 + n) + 1) * 2 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 2 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 2 by norm_num)]
      exact_mod_cast h2
  have hA : A047215 n = ⌊(5 * (n : ℚ)) / 2⌋ := rfl
  rw [ha, hA, hfloor]

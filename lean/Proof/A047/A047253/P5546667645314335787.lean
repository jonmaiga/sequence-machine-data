import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(6, n)]` -/
theorem A047253.P5546667645314335787.correct : A047253.P5546667645314335787.Spec := by
  classical
  intro n
  have hf : ∀ j, P5546667645314335787.f1 j = Nat.lcm 6 j := by
    intro j
    simp [P5546667645314335787.f1]
  have hiff : ∀ x : ℕ, (∀ j, P5546667645314335787.f1 j ≠ x) ↔ x % 6 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      have h6dvd : 6 ∣ x := ⟨x / 6, by omega⟩
      have hlcm : Nat.lcm 6 x = x :=
        Nat.dvd_antisymm (Nat.lcm_dvd h6dvd dvd_rfl) (Nat.dvd_lcm_right 6 x)
      simp [hf x, hlcm]
    · intro hx j hj
      rw [hf j] at hj
      have hdvd : 6 ∣ x := by
        rw [← hj]
        exact Nat.dvd_lcm_left 6 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5546667645314335787.f1 j ≠ x) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 0
      · have hp : ¬ (∀ j, P5546667645314335787.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5546667645314335787.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P5546667645314335787.f1 j ≠ (n + 1 + n / 5) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P5546667645314335787.f1 j ≠ x) (n + 1 + n / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P5546667645314335787.f1 j ≠ x) n = n + 1 + n / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5546667645314335787.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P5546667645314335787.a n = n + 1 + n / 5 := by
    simp only [P5546667645314335787.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = (((n / 5 + 1 : ℕ)) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (n / 5 + 1) * 5 ≤ n + 5 := by omega
    have h2 : n + 5 < ((n / 5 + 1) + 1) * 5 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      exact_mod_cast h2
  have hA : A047253 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 5) / 5⌋ := rfl
  have hRHS : A047253 (n + 1) = ((n + 1 + n / 5 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    push_cast
    ring
  rw [ha, hRHS]

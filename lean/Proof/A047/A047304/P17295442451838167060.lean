import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(7, n)]` -/
theorem A047304.P17295442451838167060.correct : A047304.P17295442451838167060.Spec := by
  classical
  intro n
  have hf : ∀ j, P17295442451838167060.f1 j = Nat.lcm 7 j := by
    intro j
    simp [P17295442451838167060.f1]
  have hiff : ∀ x : ℕ, (∀ j, P17295442451838167060.f1 j ≠ x) ↔ x % 7 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      have h7dvd : 7 ∣ x := ⟨x / 7, by omega⟩
      have hlcm : Nat.lcm 7 x = x :=
        Nat.dvd_antisymm (Nat.lcm_dvd h7dvd dvd_rfl) (Nat.dvd_lcm_right 7 x)
      simp [hf x, hlcm]
    · intro hx j hj
      rw [hf j] at hj
      have hdvd : 7 ∣ x := by
        rw [← hj]
        exact Nat.dvd_lcm_left 7 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P17295442451838167060.f1 j ≠ x) m = m - (m + 6) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 0
      · have hp : ¬ (∀ j, P17295442451838167060.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P17295442451838167060.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P17295442451838167060.f1 j ≠ (n + 1 + n / 6) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P17295442451838167060.f1 j ≠ x) (n + 1 + n / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P17295442451838167060.f1 j ≠ x) n = n + 1 + n / 6 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P17295442451838167060.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P17295442451838167060.a n = n + 1 + n / 6 := by
    simp only [P17295442451838167060.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) + 6) / 6⌋ = (((n / 6 + 1 : ℕ)) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : (n / 6 + 1) * 6 ≤ n + 6 := by omega
    have h2 : n + 6 < ((n / 6 + 1) + 1) * 6 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h2
  have hA : A047304 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 6) / 6⌋ := rfl
  have hRHS : A047304 (n + 1) = ((n + 1 + n / 6 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    push_cast
    ring
  rw [ha, hRHS]

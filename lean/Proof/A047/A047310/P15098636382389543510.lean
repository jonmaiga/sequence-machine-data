import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2+lcm(n, 7)]` -/
theorem A047310.P15098636382389543510.correct : A047310.P15098636382389543510.Spec := by
  classical
  intro n
  have hf : ∀ j, P15098636382389543510.f1 j = 2 + Nat.lcm j 7 := by
    intro j
    simp [P15098636382389543510.f1]
  have hiff : ∀ x : ℕ, (∀ j, P15098636382389543510.f1 j ≠ x) ↔ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x - 2)
      have h7dvd : 7 ∣ (x - 2) := by omega
      have hlcm : Nat.lcm (x - 2) 7 = x - 2 :=
        Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl h7dvd) (Nat.dvd_lcm_left (x - 2) 7)
      rw [hf (x - 2), hlcm]
      omega
    · intro hx j hj
      rw [hf j] at hj
      have hdvd : 7 ∣ Nat.lcm j 7 := Nat.dvd_lcm_right j 7
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P15098636382389543510.f1 j ≠ x) m = m - (m + 4) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 2
      · have hp : ¬ (∀ j, P15098636382389543510.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P15098636382389543510.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P15098636382389543510.f1 j ≠ (n + (n + 4) / 6) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P15098636382389543510.f1 j ≠ x) (n + (n + 4) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P15098636382389543510.f1 j ≠ x) n = n + (n + 4) / 6 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P15098636382389543510.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P15098636382389543510.a n = n + (n + 4) / 6 := by
    simp only [P15098636382389543510.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊(((n : ℤ) - 2 : ℚ)) / 6⌋ = (((n + 4) / 6 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    have h1z : ((((n + 4) / 6 : ℕ) : ℤ) - 1) * 6 ≤ (n : ℤ) - 2 := by omega
    have h2z : (n : ℤ) - 2 < ((((n + 4) / 6 : ℕ) : ℤ) - 1 + 1) * 6 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h1z
    · rw [div_lt_iff₀ (show (0 : ℚ) < 6 by norm_num)]
      exact_mod_cast h2z
  have hA : A047310 (n + 1) = (n : ℤ) + 1 + ⌊(((n : ℤ) - 2 : ℚ)) / 6⌋ := rfl
  have hRHS : A047310 (n + 1) = ((n + (n + 4) / 6 : ℕ) : ℤ) := by
    rw [hA, hfloor]
    simp only [Nat.cast_add]
    ring
  rw [ha, hRHS]

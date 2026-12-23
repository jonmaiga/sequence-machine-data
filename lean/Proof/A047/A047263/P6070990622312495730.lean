import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3+lcm(6, n)]` -/
theorem A047263.P6070990622312495730.correct : A047263.P6070990622312495730.Spec := by
  classical
  intro n
  have hf : ∀ j, P6070990622312495730.f1 j = 3 + Nat.lcm 6 j := by
    intro j
    simp [P6070990622312495730.f1]
  have hiff : ∀ x : ℕ, (∀ j, P6070990622312495730.f1 j ≠ x) ↔ x % 6 ≠ 3 := by
    intro x
    constructor
    · intro hx hmod
      have hdvd : 6 ∣ x - 3 := ⟨x / 6, by omega⟩
      have hlcm : Nat.lcm 6 (x - 3) = x - 3 :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right 6 (x - 3))
      apply hx (x - 3)
      rw [hf (x - 3), hlcm]
      omega
    · intro hx j hj
      rw [hf j] at hj
      have h6 : 6 ∣ Nat.lcm 6 j := Nat.dvd_lcm_left 6 j
      obtain ⟨k, hk⟩ := h6
      apply hx
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P6070990622312495730.f1 j ≠ x) m = m - (m + 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 3
      · have hp : ¬ (∀ j, P6070990622312495730.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P6070990622312495730.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P6070990622312495730.f1 j ≠ (n + (n + 2) / 5) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P6070990622312495730.f1 j ≠ x) (n + (n + 2) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P6070990622312495730.f1 j ≠ x) n = n + (n + 2) / 5 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P6070990622312495730.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P6070990622312495730.a n = n + (n + 2) / 5 := by
    simp only [P6070990622312495730.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    have h1 : ((n + 2) / 5 : ℕ) * 5 ≤ n + 2 := by omega
    have h2 : n + 2 < (((n + 2) / 5 : ℕ) + 1) * 5 := by omega
    have h1q : (((n + 2) / 5 : ℕ) : ℚ) * 5 ≤ (n : ℚ) + 2 := by exact_mod_cast h1
    have h2q : (n : ℚ) + 2 < ((((n + 2) / 5 : ℕ) : ℚ) + 1) * 5 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
      linarith
    · rw [div_lt_iff₀ (show (0 : ℚ) < 5 by norm_num)]
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Int.cast_add]
      linarith
  have hA : A047263 (n + 1) = (n : ℤ) + 1 + ⌊((n : ℤ) - 3 : ℚ) / 5⌋ := rfl
  rw [ha, hA, hfloor]
  push_cast
  ring

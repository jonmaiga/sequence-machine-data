import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3+lcm(n, 7)]` -/
theorem A047318.P5144617717469267934.correct : A047318.P5144617717469267934.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P5144617717469267934.f1 j = 3 + Nat.lcm j 7 := by
    intro j
    simp only [P5144617717469267934.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P5144617717469267934.f1 j ≠ x) ↔ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      apply h (x - 3)
      rw [hf1]
      have hdiv : 7 ∣ (x - 3) := ⟨x / 7, by omega⟩
      have hlcm : Nat.lcm (x - 3) 7 = x - 3 := by
        apply Nat.dvd_antisymm
        · apply Nat.lcm_dvd
          · exact dvd_refl _
          · exact hdiv
        · exact Nat.dvd_lcm_left (x - 3) 7
      rw [hlcm]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 7 ∣ Nat.lcm j 7 := Nat.dvd_lcm_right j 7
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P5144617717469267934.a k =
      Nat.nth (fun x => ∀ j, P5144617717469267934.f1 j ≠ x) k := by
    intro k
    simp only [P5144617717469267934.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P5144617717469267934.f1 j ≠ x) m = m - (m + 3) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 3
      · have hpm : ¬ ∀ j, P5144617717469267934.f1 j ≠ m :=
          fun hp => ((hp_iff m).mp hp) hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P5144617717469267934.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P5144617717469267934.f1 j ≠ n + (n + 3) / 6 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P5144617717469267934.f1 j ≠ x)
      (n + (n + 3) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P5144617717469267934.f1 j ≠ x) n =
      n + (n + 3) / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P5144617717469267934.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = (((n + 3) / 6 : ℕ) : ℤ) - 1 := by
    set q := (n + 3) / 6 with hqdef
    set r := (n + 3) % 6 with hrdef
    have hdecomp : n + 3 = 6 * q + r := by omega
    have hr6N : r < 6 := by omega
    have hdecompQ : (n : ℚ) + 3 = 6 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr6 : (r : ℚ) < 6 := by exact_mod_cast hr6N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show ((n + (n + 3) / 6 : ℕ) : ℤ) = (n + 1 : ℤ) + ⌊((n : ℤ) - 3 : ℚ) / 6⌋
  rw [hfloor]
  push_cast
  ring

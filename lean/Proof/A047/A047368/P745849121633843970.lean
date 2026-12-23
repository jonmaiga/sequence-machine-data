import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(7, n)-1]` -/
theorem A047368.P745849121633843970.correct : A047368.P745849121633843970.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P745849121633843970.f1 j = (Nat.lcm 7 j : ℤ) - 1 := by
    intro j
    simp only [P745849121633843970.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P745849121633843970.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h hx
      apply h (x + 1)
      rw [hf1]
      have hdvd7 : 7 ∣ x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hlcm : Nat.lcm 7 (x + 1) = x + 1 := by
        apply Nat.dvd_antisymm
        · apply Nat.lcm_dvd hdvd7 (dvd_refl _)
        · exact Nat.dvd_lcm_right 7 (x + 1)
      rw [hlcm]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 7 ∣ Nat.lcm 7 j := Nat.dvd_lcm_left 7 j
      obtain ⟨k, hk⟩ := hdvd
      have hnat : Nat.lcm 7 j = x + 1 := by omega
      omega
  have ha_eq : ∀ k : ℕ, P745849121633843970.a k =
      Nat.nth (fun x => ∀ j, P745849121633843970.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P745849121633843970.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P745849121633843970.f1 j ≠ (x : ℤ)) m = m - m / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 6
      · have hpm : ¬ ∀ j, P745849121633843970.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P745849121633843970.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P745849121633843970.f1 j ≠ ((n + n / 6 : ℕ) : ℤ) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P745849121633843970.f1 j ≠ (x : ℤ))
      (n + n / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P745849121633843970.f1 j ≠ (x : ℤ)) n =
      n + n / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P745849121633843970.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊(7 * (n : ℚ)) / 6⌋ = ((n + n / 6 : ℕ) : ℤ) := by
    set q := n / 6 with hqdef
    set r := n % 6 with hrdef
    have hdecomp : n = 6 * q + r := by omega
    have hdecompQ : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr6N : r < 6 := by omega
    have hr6 : (r : ℚ) < 6 := by exact_mod_cast hr6N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hA : A047368 (n + 1) = ⌊(7 * (n : ℚ)) / 6⌋ := by
    simp [A047368, A047368.P644137771034393929.a]
  rw [ha_eq n, hnth, hA, hfloor]

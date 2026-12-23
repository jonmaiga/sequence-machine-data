import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(6, n)-1]` -/
theorem A047226.P651128015256833255.correct : A047226.P651128015256833255.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P651128015256833255.f1 j = (Nat.lcm 6 j : ℤ) - 1 := by
    intro j
    simp only [P651128015256833255.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P651128015256833255.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro h hx
      apply h (x + 1)
      rw [hf1 (x + 1)]
      have hdvd6 : 6 ∣ x + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      have hlcm : Nat.lcm 6 (x + 1) = x + 1 :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd6 (dvd_refl _)) (Nat.dvd_lcm_right 6 (x + 1))
      rw [hlcm]
      push_cast
      ring
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 6 ∣ Nat.lcm 6 j := Nat.dvd_lcm_left 6 j
      have heq : Nat.lcm 6 j = x + 1 := by
        have h2 : ((Nat.lcm 6 j : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast h2
      omega
  have ha_eq : ∀ k : ℕ, P651128015256833255.a k =
      Nat.nth (fun x => ∀ j, P651128015256833255.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P651128015256833255.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P651128015256833255.f1 j ≠ (x : ℤ)) m = m - m / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 5
      · have hpm : ¬ ∀ j, P651128015256833255.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P651128015256833255.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P651128015256833255.f1 j ≠ ((6 * n / 5 : ℕ) : ℤ) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P651128015256833255.f1 j ≠ (x : ℤ))
      (6 * n / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P651128015256833255.f1 j ≠ (x : ℤ)) n =
      6 * n / 5 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P651128015256833255.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊(6 * (n : ℚ)) / 5⌋ = ((6 * n / 5 : ℕ) : ℤ) := by
    set q := 6 * n / 5 with hqdef
    set r := (6 * n) % 5 with hrdef
    have hdecomp : 6 * n = 5 * q + r := by omega
    have hr5N : r < 5 := by omega
    have hdecompQ : (6 * (n : ℚ)) / 5 = (q : ℚ) + (r : ℚ) / 5 := by
      have h : ((6 * n : ℕ) : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
        exact_mod_cast hdecomp
      push_cast at h
      field_simp
      linarith
    have hr5 : (r : ℚ) < 5 := by exact_mod_cast hr5N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [hdecompQ, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show ((6 * n / 5 : ℕ) : ℤ) = ⌊(6 * (n : ℚ)) / 5⌋
  rw [hfloor]

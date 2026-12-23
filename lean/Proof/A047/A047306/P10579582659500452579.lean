import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[1+lcm(n, 7)]` -/
theorem A047306.P10579582659500452579.correct : A047306.P10579582659500452579.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P10579582659500452579.f1 j = 1 + Nat.lcm j 7 := by
    intro j
    simp only [P10579582659500452579.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P10579582659500452579.f1 j ≠ x) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h (x - 1)
      rw [hf1]
      have hdvd : 7 ∣ x - 1 := by omega
      have hlcm : Nat.lcm (x - 1) 7 = x - 1 := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd dvd_rfl hdvd
        · exact Nat.dvd_lcm_left (x - 1) 7
      rw [hlcm]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 7 ∣ Nat.lcm j 7 := Nat.dvd_lcm_right j 7
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P10579582659500452579.a k =
      Nat.nth (fun x => ∀ j, P10579582659500452579.f1 j ≠ x) k := by
    intro k
    simp only [P10579582659500452579.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10579582659500452579.f1 j ≠ x) m = m - (m + 5) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 1
      · have hpm : ¬ ∀ j, P10579582659500452579.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P10579582659500452579.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P10579582659500452579.f1 j ≠ n + (n + 5) / 6 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P10579582659500452579.f1 j ≠ x)
      (n + (n + 5) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P10579582659500452579.f1 j ≠ x) n =
      n + (n + 5) / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P10579582659500452579.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊((n : ℤ) - 1 : ℚ) / 6⌋ = (((n + 5) / 6 : ℕ) : ℤ) - 1 := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [Int.floor_eq_iff]
      constructor <;> norm_num
    · have hn1 : 1 ≤ n := by omega
      set q := (n - 1) / 6 with hqdef
      set r := (n - 1) % 6 with hrdef
      have hdecomp : n = 6 * q + r + 1 := by omega
      have hr6N : r < 6 := by omega
      have hqeq : (n + 5) / 6 = q + 1 := by omega
      have hcast : ((n : ℤ) - 1 : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by
        have hnQ : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) + 1 := by
          exact_mod_cast hdecomp
        have h1 : ((n : ℤ) - 1 : ℚ) = (n : ℚ) - 1 := by
          push_cast
          ring
        rw [h1, hnQ]
        ring
      have hr6 : (r : ℚ) < 6 := by exact_mod_cast hr6N
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
      rw [hcast, Int.floor_eq_iff, hqeq]
      push_cast
      constructor <;> linarith
  rw [ha_eq n, hnth]
  show ((n + (n + 5) / 6 : ℕ) : ℤ) =
    (n + 1 : ℤ) + ⌊((n : ℤ) - 1 : ℚ) / 6⌋
  rw [hfloor]
  push_cast
  ring

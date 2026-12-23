import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*comp[lcm(3, n)]-2` -/
theorem A047238.P5943564360171938976.correct : A047238.P5943564360171938976.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P5943564360171938976.f1 j = Nat.lcm 3 j := by
    intro j
    simp only [P5943564360171938976.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P5943564360171938976.f1 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1]
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.dvd_of_mod_eq_zero hx
        · exact dvd_refl x
      · exact Nat.dvd_lcm_right 3 x
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 3 ∣ Nat.lcm 3 j := Nat.dvd_lcm_left 3 j
      rw [hj] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P5943564360171938976.a k =
      (2 * Nat.nth (fun x => ∀ j, P5943564360171938976.f1 j ≠ x) k : ℤ) - 2 := by
    intro k
    simp only [P5943564360171938976.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P5943564360171938976.f1 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 = 0
      · have hpm : ¬ ∀ j, P5943564360171938976.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P5943564360171938976.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P5943564360171938976.f1 j ≠ n + 1 + n / 2 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P5943564360171938976.f1 j ≠ x)
      (n + 1 + n / 2) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P5943564360171938976.f1 j ≠ x) n =
      n + 1 + n / 2 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P5943564360171938976.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have htarget : A047238 (n + 1) = 2 * ⌊(3 * (n : ℚ)) / 2⌋ := by
    simp [A047238, A047238.P14260397073045125418.a]
  have hfloor : ⌊(3 * (n : ℚ)) / 2⌋ = ((n + n / 2 : ℕ) : ℤ) := by
    set q := n / 2 with hqdef
    set r := n % 2 with hrdef
    have hdecomp : n = 2 * q + r := by omega
    have hdecompQ : (n : ℚ) = 2 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr2N : r < 2 := by omega
    have hr2 : (r : ℚ) < 2 := by exact_mod_cast hr2N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth, htarget, hfloor]
  push_cast
  ring

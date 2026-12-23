import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(4, n)]+1+n` -/
theorem A047292.P18106747070079249991.correct : A047292.P18106747070079249991.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P18106747070079249991.f1 j = Nat.lcm 4 j := by
    intro j
    simp only [P18106747070079249991.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P18106747070079249991.f1 j ≠ x) ↔ x % 4 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1]
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.dvd_of_mod_eq_zero hx
        · exact dvd_refl x
      · exact Nat.dvd_lcm_right 4 x
    · intro hx j hj
      rw [hf1 j] at hj
      have hdvd : 4 ∣ Nat.lcm 4 j := Nat.dvd_lcm_left 4 j
      rw [hj] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  have ha_eq : ∀ k : ℕ, P18106747070079249991.a k =
      Nat.nth (fun x => ∀ j, P18106747070079249991.f1 j ≠ x) k + 1 + k := by
    intro k
    simp only [P18106747070079249991.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P18106747070079249991.f1 j ≠ x) m = m - (m + 3) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 0
      · have hpm : ¬ ∀ j, P18106747070079249991.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P18106747070079249991.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P18106747070079249991.f1 j ≠ n + 1 + n / 3 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P18106747070079249991.f1 j ≠ x)
      (n + 1 + n / 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P18106747070079249991.f1 j ≠ x) n =
      n + 1 + n / 3 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P18106747070079249991.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  set q := n / 3 with hqdef
  set r := n % 3 with hrdef
  have hdecomp : n = 3 * q + r := by omega
  have hfloor : ⌊((7 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ = 2 * (n : ℤ) + 2 + (q : ℤ) := by
    have hdecompQ : (n : ℚ) = 3 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr3N : r < 3 := by omega
    have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr3N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show (((n + 1 + q) + 1 + n : ℕ) : ℤ) =
    ⌊((7 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋
  rw [hfloor]
  push_cast
  ring

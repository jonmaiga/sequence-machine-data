import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-1)]` with `a(0)=3` -/
theorem A047318.P4262208370439155386.correct : A047318.P4262208370439155386.Spec := by
  intro n
  classical
  have hf_rec : ∀ k : ℕ, 1 ≤ k →
      P4262208370439155386.f1 k = 7 + P4262208370439155386.f1 (k - 1) := by
    intro k hk
    have hlt : k - 1 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [3]
      (fun n f1 => 7 + f1 (n - 1)) k (by simpa using hk)
    simpa [P4262208370439155386.f1, hlt] using h
  have hf0 : P4262208370439155386.f1 0 = 3 := by
    simp [P4262208370439155386.f1, SequenceMachineLib.rec_of_lt]
  have hf : ∀ j : ℕ, P4262208370439155386.f1 j = 3 + 7 * j := by
    intro j
    induction j with
    | zero => simp [hf0]
    | succ j ih =>
        rw [hf_rec (j + 1) (by omega)]
        have hj : j + 1 - 1 = j := by omega
        rw [hj, ih]
        ring
  have hp : ∀ x : ℕ, (∀ j : ℕ, P4262208370439155386.f1 j ≠ x) ↔ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      exact h (x / 7) (by rw [hf (x / 7)]; omega)
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ, P4262208370439155386.f1 j ≠ x) m =
        m - (m + 3) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hm : ∀ j : ℕ, P4262208370439155386.f1 j ≠ m
        · rw [if_pos hm]
          have hmod : m % 7 ≠ 3 := (hp m).mp hm
          omega
        · rw [if_neg hm]
          have hmod : m % 7 = 3 := by
            by_contra hne
            exact hm ((hp m).mpr hne)
          omega
  have hpb : ∀ j : ℕ, P4262208370439155386.f1 j ≠ n + (n + 3) / 6 := by
    rw [hp (n + (n + 3) / 6)]
    omega
  have hcountb :
      Nat.count (fun x : ℕ => ∀ j : ℕ, P4262208370439155386.f1 j ≠ x)
        (n + (n + 3) / 6) = n := by
    rw [hcount (n + (n + 3) / 6)]
    omega
  have ha : P4262208370439155386.a n = n + (n + 3) / 6 := by
    have hnth := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ,
      P4262208370439155386.f1 j ≠ x) hpb
    rw [hcountb] at hnth
    simpa only [P4262208370439155386.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq] using hnth
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = (((n + 3) / 6 : ℕ) : ℤ) - 1 := by
    set q := (n + 3) / 6 with hq_def
    set r := (n + 3) % 6 with hr_def
    have h_eq : n + 3 = 6 * q + r := by omega
    have hr : r < 6 := by
      rw [hr_def]
      exact Nat.mod_lt _ (by norm_num)
    have h_eq_q : (n : ℚ) + 3 = 6 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast h_eq
    have hr_q : (r : ℚ) < 6 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have h_expr : (((n : ℤ) - 3 : ℚ) / 6) = (q : ℚ) - 1 + (r : ℚ) / 6 := by
      push_cast
      linarith
    have hz : ((((q : ℤ) - 1 : ℤ)) : ℚ) = (q : ℚ) - 1 := by simp
    rw [Int.floor_eq_iff, hz, h_expr]
    constructor <;> linarith
  rw [ha]
  simp only [A047318, A047318.P2905461629642307148.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring

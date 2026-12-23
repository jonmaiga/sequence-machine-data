import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n+2+n)/5]` -/
theorem A047215.P4936735239326382375.correct : A047215.P4936735239326382375.Spec := by
  intro n
  set m := 5 * n / 2 with hm
  have hle : 2 * m ≤ 5 * n := by rw [hm]; omega
  have hlt : 5 * n < 2 * m + 2 := by rw [hm]; omega
  have hps : (n : ℚ) < P4936735239326382375.f1 m := by
    simp only [P4936735239326382375.f1, SequenceMachineLib.memo_apply]
    have hc : ((5 * n : ℕ) : ℚ) < ((2 * m + 2 : ℕ) : ℚ) := by exact_mod_cast hlt
    push_cast at hc
    linarith
  have hp_not : ∀ j : ℕ, j < m → ¬ (n : ℚ) < P4936735239326382375.f1 j := by
    intro j hj h
    simp only [P4936735239326382375.f1, SequenceMachineLib.memo_apply] at h
    have hc : ((5 * n : ℕ) : ℚ) < ((2 * j + 2 : ℕ) : ℚ) := by
      push_cast
      linarith
    have hNat : 5 * n < 2 * j + 2 := by exact_mod_cast hc
    omega
  have hcount_aux : ∀ k : ℕ, k ≤ m →
      Nat.count (fun j => (n : ℚ) < P4936735239326382375.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, ih (by omega)]
      have hknot : ¬ (n : ℚ) < P4936735239326382375.f1 k := hp_not k (by omega)
      simp [hknot]
  have hcount : Nat.count (fun j => (n : ℚ) < P4936735239326382375.f1 j) m = 0 :=
    hcount_aux _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P4936735239326382375.f1 j) 0 = m := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P4936735239326382375.f1 j) hps
    rw [hcount] at h
    exact h
  unfold P4936735239326382375.a
  unfold A047215
  unfold A047215.P13086733239284223739.a
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth]
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have hc : ((2 * m : ℕ) : ℚ) ≤ ((5 * n : ℕ) : ℚ) := by exact_mod_cast hle
    push_cast at hc
    linarith
  · have hc : ((5 * n : ℕ) : ℚ) < ((2 * m + 2 : ℕ) : ℚ) := by exact_mod_cast hlt
    push_cast at hc
    linarith

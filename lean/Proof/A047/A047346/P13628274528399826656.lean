import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(2*(n+3)/7)]` -/
theorem A047346.P13628274528399826656.correct : A047346.P13628274528399826656.Spec := by
  intro n
  set k := (7 * n + 2) / 2 with hkdef
  have hk_lb1 : 7 * n + 1 ≤ 2 * k := by omega
  have hk_lb2 : 2 * k ≤ 7 * n + 2 := by omega
  have hf1 : ∀ j : ℕ, P13628274528399826656.f1 j = ⌊(2 * ((j : ℚ) + 3)) / 7⌋ := by
    intro j
    simp [P13628274528399826656.f1]
  have hp_k : (n : ℤ) < P13628274528399826656.f1 k := by
    rw [hf1 k]
    have hle : (n : ℚ) + 1 ≤ (2 * ((k : ℚ) + 3)) / 7 := by
      have hq : ((7 * n + 1 : ℕ) : ℚ) ≤ ((2 * k : ℕ) : ℚ) := by
        exact_mod_cast hk_lb1
      push_cast at hq
      linarith
    have hfloor : (n : ℤ) + 1 ≤ ⌊(2 * ((k : ℚ) + 3)) / 7⌋ := by
      apply Int.le_floor.mpr
      push_cast
      exact hle
    omega
  have hp_min : ∀ j : ℕ, j < k → ¬ ((n : ℤ) < P13628274528399826656.f1 j) := by
    intro j hjlt hp
    rw [hf1 j] at hp
    have hfloor : (n : ℤ) + 1 ≤ ⌊(2 * ((j : ℚ) + 3)) / 7⌋ := by omega
    have hr := Int.le_floor.mp hfloor
    push_cast at hr
    have hle_nat : 7 * n + 1 ≤ 2 * j := by
      have hq : ((7 * n + 1 : ℕ) : ℚ) ≤ ((2 * j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    omega
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℤ) < P13628274528399826656.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P13628274528399826656.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℤ) < P13628274528399826656.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P13628274528399826656.f1 j) k = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P13628274528399826656.f1 j) 0 = k := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P13628274528399826656.f1 j) hp_k
    rw [hcount] at h
    exact h
  have ha_eq : P13628274528399826656.a n = k := by
    simp only [P13628274528399826656.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth]
  rw [ha_eq]
  have hRhs : A047346 (n + 1) = (k : ℤ) := by
    have h1 : A047346 (n + 1) = ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 2⌋ := by
      simp [A047346, A047346.P15338646507102872476.a]
    rw [h1, Int.floor_eq_iff]
    have hq1 : ((2 * k : ℕ) : ℚ) ≤ ((7 * n + 2 : ℕ) : ℚ) := by
      exact_mod_cast hk_lb2
    have hq2 : ((7 * n + 2 : ℕ) : ℚ) < ((2 * (k + 1) : ℕ) : ℚ) := by
      have hlt : 7 * n + 2 < 2 * (k + 1) := by omega
      exact_mod_cast hlt
    push_cast at hq1 hq2
    constructor <;> push_cast <;> linarith
  exact hRhs.symm

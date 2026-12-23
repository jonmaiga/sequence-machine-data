import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(2*n+1+n)/7]` -/
theorem A047390.P313190516103668187.correct : A047390.P313190516103668187.Spec := by
  intro n
  set k : ℤ := ⌈(n : ℚ) / 3⌉ with hk_def
  have hleQ : (n : ℚ) / 3 ≤ (k : ℚ) := Int.le_ceil _
  have hltQ : (k : ℚ) < (n : ℚ) / 3 + 1 := Int.ceil_lt_add_one _
  have hk0 : 0 ≤ k := by
    have h0 : (0 : ℚ) ≤ (k : ℚ) := le_trans (by positivity) hleQ
    exact_mod_cast h0
  set c : ℕ := k.toNat with hc_def
  have hc_int : (c : ℤ) = k := Int.toNat_of_nonneg hk0
  set m : ℕ := 2 * n + c with hm_def
  have hm_int : (m : ℤ) = 2 * (n : ℤ) + k := by
    rw [hm_def]
    push_cast
    rw [hc_int]
  have hge3_int : (n : ℤ) ≤ 3 * k := by
    have h : ((n : ℤ) : ℚ) ≤ ((3 * k : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hlt3_int : 3 * k < (n : ℤ) + 3 := by
    have h : ((3 * k : ℤ) : ℚ) < (((n : ℤ) + 3 : ℤ) : ℚ) := by
      push_cast
      push_cast at hltQ
      linarith
    exact_mod_cast h
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < P313190516103668187.f1 j) ↔ 7 * n < 3 * j + 1 := by
    intro j
    simp only [P313190516103668187.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h' : ((7 * n : ℕ) : ℚ) < ((3 * j + 1 : ℕ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h'
    · intro h
      have h' : ((7 * n : ℕ) : ℚ) < ((3 * j + 1 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
  have hpm_int : 7 * (n : ℤ) < 3 * (m : ℤ) + 1 := by omega
  have hpm : 7 * n < 3 * m + 1 := by exact_mod_cast hpm_int
  have hpm_prop : (n : ℚ) < P313190516103668187.f1 m := (hp_iff m).mpr hpm
  have hmin : ∀ j : ℕ, j < m → ¬ ((n : ℚ) < P313190516103668187.f1 j) := by
    intro j hj hlt_prop
    have hlt : 7 * n < 3 * j + 1 := (hp_iff j).mp hlt_prop
    have hj_int : (j : ℤ) < (m : ℤ) := by exact_mod_cast hj
    have hlt_int : 7 * (n : ℤ) < 3 * (j : ℤ) + 1 := by exact_mod_cast hlt
    omega
  have hcount_aux : ∀ t : ℕ, (∀ j : ℕ, j < t → ¬ ((n : ℚ) < P313190516103668187.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P313190516103668187.f1 j) t = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro h
      have ht : ¬ ((n : ℚ) < P313190516103668187.f1 t) := h t (by omega)
      simp [Nat.count_succ, ih (fun j hj => h j (by omega)), ht]
  have hcount : Nat.count (fun j => (n : ℚ) < P313190516103668187.f1 j) m = 0 :=
    hcount_aux m hmin
  have hnth : Nat.nth (fun j => (n : ℚ) < P313190516103668187.f1 j) 0 = m := by
    rw [← hcount]
    exact Nat.nth_count hpm_prop
  have ha : P313190516103668187.a n = m := by
    simp only [P313190516103668187.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hm_int, ← hk_def]

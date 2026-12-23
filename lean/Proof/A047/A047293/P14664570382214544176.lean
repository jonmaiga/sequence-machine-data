import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(4*(n+1)/7)]` -/
theorem A047293.P14664570382214544176.correct : A047293.P14664570382214544176.Spec := by
  intro n
  have hf : ∀ j : ℕ, P14664570382214544176.f1 j =
      ⌊4 * ((j : ℚ) + 1) / 7 + 1 / 2⌋ := by
    intro j
    simp only [P14664570382214544176.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    split_ifs with h
    · congr 1 <;> push_cast <;> ring
    · exfalso
      push_cast at h
      have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      linarith
  set t : ℕ := (7 * n + 3) / 4 with ht_def
  have ht_lo : 14 * n ≤ 8 * t + 1 := by
    rw [ht_def]
    omega
  have ht_hi : 8 * t ≤ 14 * n + 6 := by
    rw [ht_def]
    omega
  have hrhs : A047293 (n + 1) = (t : ℤ) := by
    simp only [A047293, A047293.P14738419033984554259.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    have hC1 : (7 * (n : ℚ) + 2) / 2 ≤ ((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) :=
      Int.le_ceil _
    have hC2 : ((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) < (7 * (n : ℚ) + 2) / 2 + 1 :=
      Int.ceil_lt_add_one _
    have hC1z : 7 * (n : ℤ) + 2 ≤ 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ := by
      have hq : ((7 * (n : ℤ) + 2 : ℤ) : ℚ) ≤
          ((2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    have hC2z : 2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ < 7 * (n : ℤ) + 4 := by
      have hq : ((2 * ⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) <
          ((7 * (n : ℤ) + 4 : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    have hd1 : 4 * (t : ℤ) ≤ 7 * (n : ℤ) + 3 := by
      have hnat : 4 * t ≤ 7 * n + 3 := by
        rw [ht_def]
        omega
      exact_mod_cast hnat
    have hd2 : 7 * (n : ℤ) + 3 < 4 * ((t : ℤ) + 1) := by
      have hnat : 7 * n + 3 < 4 * (t + 1) := by
        rw [ht_def]
        omega
      exact_mod_cast hnat
    have hCt1 : 2 * (t : ℤ) ≤ ⌈(7 * (n : ℚ) + 2) / 2⌉ := by omega
    have hCt2 : ⌈(7 * (n : ℚ) + 2) / 2⌉ ≤ 2 * (t : ℤ) + 1 := by omega
    constructor
    · push_cast
      have hq : (2 : ℚ) * (t : ℚ) ≤ ((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) := by
        exact_mod_cast hCt1
      linarith
    · push_cast
      have hq : ((⌈(7 * (n : ℚ) + 2) / 2⌉ : ℤ) : ℚ) ≤ (2 : ℚ) * (t : ℚ) + 1 := by
        exact_mod_cast hCt2
      linarith
  have hp : (n : ℤ) < P14664570382214544176.f1 t := by
    rw [hf]
    have hle_floor : (n : ℤ) + 1 ≤ ⌊4 * ((t : ℚ) + 1) / 7 + 1 / 2⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have htq : (14 : ℚ) * (n : ℚ) ≤ 8 * (t : ℚ) + 1 := by
        exact_mod_cast ht_lo
      linarith
    omega
  have hmin : ∀ j : ℕ, j < t →
      ¬ (n : ℤ) < P14664570382214544176.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hfloor_le : ((⌊4 * ((j : ℚ) + 1) / 7 + 1 / 2⌋ : ℤ) : ℚ) ≤
        4 * ((j : ℚ) + 1) / 7 + 1 / 2 := Int.floor_le _
    have hjq : (j : ℚ) + 1 ≤ (t : ℚ) := by exact_mod_cast hj
    have htq : (8 : ℚ) * (t : ℚ) ≤ 14 * (n : ℚ) + 6 := by
      exact_mod_cast ht_hi
    have hq : ((⌊4 * ((j : ℚ) + 1) / 7 + 1 / 2⌋ : ℤ) : ℚ) < (n : ℚ) + 1 := by
      linarith
    have hlt1 : ⌊4 * ((j : ℚ) + 1) / 7 + 1 / 2⌋ < (n : ℤ) + 1 := by
      exact_mod_cast hq
    omega
  have hcount_gen : ∀ s : ℕ,
      (∀ j : ℕ, j < s → ¬ (n : ℤ) < P14664570382214544176.f1 j) →
      Nat.count (fun j => (n : ℤ) < P14664570382214544176.f1 j) s = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      rw [Nat.count_succ, ih (fun j hj => hs j (by omega))]
      simp [hs s (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P14664570382214544176.f1 j)
      t = 0 :=
    hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P14664570382214544176.f1 j) 0 =
      t := by
    have h : Nat.nth (fun j => (n : ℤ) < P14664570382214544176.f1 j)
        (Nat.count (fun j => (n : ℤ) < P14664570382214544176.f1 j) t) = t :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  have ha_nat : P14664570382214544176.a n = t := by
    simp only [P14664570382214544176.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha_nat, hrhs]

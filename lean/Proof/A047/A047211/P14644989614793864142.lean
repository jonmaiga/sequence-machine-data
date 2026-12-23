import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(2*n/5)]` -/
theorem A047211.P14644989614793864142.correct : A047211.P14644989614793864142.Spec := by
  intro n
  have hf : ∀ j : ℕ, P14644989614793864142.f1 j =
      ⌊2 * (j : ℚ) / 5 + 1 / 2⌋ := by
    intro j
    have hnn : (0 : ℚ) ≤ (2 * (j : ℚ)) / 5 := by positivity
    simp only [P14644989614793864142.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnn]
  set t : ℕ := (5 * n + 4) / 2 with ht_def
  have ht_lo : 5 * n + 3 ≤ 2 * t := by
    rw [ht_def]
    omega
  have ht_hi : 2 * t ≤ 5 * n + 4 := by
    rw [ht_def]
    omega
  have hrhs : A047211 (n + 1) = (t : ℤ) := by
    simp only [A047211, A047211.P10684365419196022645.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    have h1q : (5 : ℚ) * (n : ℚ) + 3 ≤ 2 * (t : ℚ) := by
      exact_mod_cast ht_lo
    have h2q : 2 * (t : ℚ) ≤ 5 * (n : ℚ) + 4 := by
      exact_mod_cast ht_hi
    constructor <;> push_cast <;> linarith
  have hp : (n : ℤ) < P14644989614793864142.f1 t := by
    rw [hf t]
    have hle_floor : (n : ℤ) + 1 ≤
        ⌊2 * (t : ℚ) / 5 + 1 / 2⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have htq : (5 : ℚ) * (n : ℚ) + 3 ≤ 2 * (t : ℚ) := by
        exact_mod_cast ht_lo
      linarith
    omega
  have hmin : ∀ j : ℕ, j < t →
      ¬ (n : ℤ) < P14644989614793864142.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hfloor_le : ((⌊2 * (j : ℚ) / 5 + 1 / 2⌋ : ℤ) : ℚ) ≤
        2 * (j : ℚ) / 5 + 1 / 2 := Int.floor_le _
    have hjq : (j : ℚ) + 1 ≤ (t : ℚ) := by
      exact_mod_cast (show j + 1 ≤ t by omega)
    have htq : 2 * (t : ℚ) ≤ 5 * (n : ℚ) + 4 := by
      exact_mod_cast ht_hi
    have hq : ((⌊2 * (j : ℚ) / 5 + 1 / 2⌋ : ℤ) : ℚ) < (n : ℚ) + 1 := by
      linarith
    have hlt1 : ⌊2 * (j : ℚ) / 5 + 1 / 2⌋ < (n : ℤ) + 1 := by
      exact_mod_cast hq
    omega
  have hcount_gen : ∀ s : ℕ,
      (∀ j : ℕ, j < s → ¬ (n : ℤ) < P14644989614793864142.f1 j) →
      Nat.count (fun j => (n : ℤ) < P14644989614793864142.f1 j) s = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      rw [Nat.count_succ, ih (fun j hj => hs j (by omega))]
      simp [hs s (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P14644989614793864142.f1 j)
      t = 0 :=
    hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P14644989614793864142.f1 j) 0 =
      t := by
    have h : Nat.nth (fun j => (n : ℤ) < P14644989614793864142.f1 j)
        (Nat.count (fun j => (n : ℤ) < P14644989614793864142.f1 j) t) = t :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  rw [hrhs]
  simp only [P14644989614793864142.a, SequenceMachineLib.memo_apply]
  rw [SequenceMachineLib.nth_eq, hnth]

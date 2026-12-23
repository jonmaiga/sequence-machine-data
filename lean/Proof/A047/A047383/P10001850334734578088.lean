import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(2*n/7)]-1` -/
theorem A047383.P10001850334734578088.correct : A047383.P10001850334734578088.Spec := by
  intro n
  have hf : ∀ j : ℕ, P10001850334734578088.f1 j =
      ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ := by
    intro j
    have hnn : (0 : ℚ) ≤ (2 * (j : ℚ)) / 7 := by positivity
    simp only [P10001850334734578088.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnn]
  set t : ℕ := (7 * n + 3) / 2 with ht_def
  have ht_lo : 7 * n + 2 ≤ 2 * t := by
    rw [ht_def]
    omega
  have ht_hi : 2 * t ≤ 7 * n + 3 := by
    rw [ht_def]
    omega
  have hrhs : A047383 (n + 1) = (t : ℤ) := by
    simp only [A047383, A047383.P13166064916328592741.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.ceil_eq_iff]
    have h1q : (7 : ℚ) * (n : ℚ) + 2 ≤ 2 * (t : ℚ) := by
      exact_mod_cast ht_lo
    have h2q : 2 * (t : ℚ) ≤ 7 * (n : ℚ) + 3 := by
      exact_mod_cast ht_hi
    constructor <;> push_cast <;> linarith
  have hp : (n : ℤ) < P10001850334734578088.f1 (t + 1) := by
    rw [hf]
    have hle_floor : (n : ℤ) + 1 ≤
        ⌊2 * ((t + 1 : ℕ) : ℚ) / 7 + 1 / 2⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have htq : (7 : ℚ) * (n : ℚ) + 2 ≤ 2 * (t : ℚ) := by
        exact_mod_cast ht_lo
      linarith
    omega
  have hmin : ∀ j : ℕ, j < t + 1 →
      ¬ (n : ℤ) < P10001850334734578088.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hfloor_le : ((⌊2 * (j : ℚ) / 7 + 1 / 2⌋ : ℤ) : ℚ) ≤
        2 * (j : ℚ) / 7 + 1 / 2 := Int.floor_le _
    have hjq : (j : ℚ) ≤ (t : ℚ) := by
      exact_mod_cast (show j ≤ t by omega)
    have htq : 2 * (t : ℚ) ≤ 7 * (n : ℚ) + 3 := by
      exact_mod_cast ht_hi
    have hq : ((⌊2 * (j : ℚ) / 7 + 1 / 2⌋ : ℤ) : ℚ) < (n : ℚ) + 1 := by
      linarith
    have hlt1 : ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ < (n : ℤ) + 1 := by
      exact_mod_cast hq
    omega
  have hcount_gen : ∀ s : ℕ,
      (∀ j : ℕ, j < s → ¬ (n : ℤ) < P10001850334734578088.f1 j) →
      Nat.count (fun j => (n : ℤ) < P10001850334734578088.f1 j) s = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      rw [Nat.count_succ, ih (fun j hj => hs j (by omega))]
      simp [hs s (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P10001850334734578088.f1 j)
      (t + 1) = 0 :=
    hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P10001850334734578088.f1 j) 0 =
      t + 1 := by
    have h : Nat.nth (fun j => (n : ℤ) < P10001850334734578088.f1 j)
        (Nat.count (fun j => (n : ℤ) < P10001850334734578088.f1 j) (t + 1)) = t + 1 :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  rw [hrhs]
  simp only [P10001850334734578088.a, SequenceMachineLib.memo_apply]
  rw [SequenceMachineLib.nth_eq, hnth]
  omega

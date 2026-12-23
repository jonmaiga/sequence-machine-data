import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(3*(n+2)/7)]` -/
theorem A047349.P12250278060123276129.correct : A047349.P12250278060123276129.Spec := by
  intro n
  have hf : ∀ j : ℕ, P12250278060123276129.f1 j =
      ⌊3 * ((j : ℚ) + 2) / 7 + 1 / 2⌋ := by
    intro j
    simp only [P12250278060123276129.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    split_ifs with h
    · congr 1 <;> push_cast <;> ring
    · exfalso
      apply h
      positivity
  set t : ℕ := 2 * n + n / 3 with ht_def
  have htA_nat : 14 * n ≤ 6 * t + 5 := by
    rw [ht_def]
    omega
  have htB_nat : 6 * t ≤ 14 * n := by
    rw [ht_def]
    omega
  have hrhs : A047349 (n + 1) = (t : ℤ) := by
    simp only [A047349, A047349.P15323562708383283295.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have h1n : 3 * (n / 3) ≤ n := by omega
      have h2n : n < 3 * (n / 3 + 1) := by omega
      have h1q : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast h1n
      have h2q : (n : ℚ) < 3 * (((n / 3 : ℕ) : ℚ) + 1) := by
        exact_mod_cast h2n
      constructor
      · simp only [Int.cast_natCast]
        linarith
      · simp only [Int.cast_natCast]
        linarith
    rw [hfloor, ht_def]
    push_cast
    ring
  have hp : (n : ℤ) < P12250278060123276129.f1 t := by
    rw [hf t]
    have hle_floor : (n : ℤ) + 1 ≤
        ⌊3 * ((t : ℚ) + 2) / 7 + 1 / 2⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have htq : (14 : ℚ) * (n : ℚ) ≤ 6 * (t : ℚ) + 5 := by
        exact_mod_cast htA_nat
      linarith
    omega
  have hmin : ∀ j : ℕ, j < t →
      ¬ (n : ℤ) < P12250278060123276129.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hfloor_le : ((⌊3 * ((j : ℚ) + 2) / 7 + 1 / 2⌋ : ℤ) : ℚ) ≤
        3 * ((j : ℚ) + 2) / 7 + 1 / 2 := Int.floor_le _
    have hjq : (j : ℚ) + 1 ≤ (t : ℚ) := by
      exact_mod_cast (show j + 1 ≤ t by omega)
    have htq : 6 * (t : ℚ) ≤ 14 * (n : ℚ) := by
      exact_mod_cast htB_nat
    have hq : ((⌊3 * ((j : ℚ) + 2) / 7 + 1 / 2⌋ : ℤ) : ℚ) < (n : ℚ) + 1 := by
      linarith
    have hlt1 : ⌊3 * ((j : ℚ) + 2) / 7 + 1 / 2⌋ < (n : ℤ) + 1 := by
      exact_mod_cast hq
    omega
  have hcount_gen : ∀ s : ℕ,
      (∀ j : ℕ, j < s → ¬ (n : ℤ) < P12250278060123276129.f1 j) →
      Nat.count (fun j => (n : ℤ) < P12250278060123276129.f1 j) s = 0 := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      rw [Nat.count_succ, ih (fun j hj => hs j (by omega))]
      simp [hs s (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P12250278060123276129.f1 j)
      t = 0 :=
    hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P12250278060123276129.f1 j) 0 =
      t := by
    have h : Nat.nth (fun j => (n : ℤ) < P12250278060123276129.f1 j)
        (Nat.count (fun j => (n : ℤ) < P12250278060123276129.f1 j) t) = t :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  rw [hrhs]
  simp only [P12250278060123276129.a, SequenceMachineLib.memo_apply]
  rw [SequenceMachineLib.nth_eq, hnth]

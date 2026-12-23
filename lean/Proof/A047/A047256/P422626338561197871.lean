import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(n+1-n/6)]` -/
theorem A047256.P422626338561197871.correct : A047256.P422626338561197871.Spec := by
  intro n
  have hf : ∀ j : ℕ, P422626338561197871.f1 j =
      ⌊(3 / 2 : ℚ) + 5 * (j : ℚ) / 6⌋ := by
    intro j
    simp only [P422626338561197871.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    split_ifs with h
    · congr 1
      push_cast
      ring
    · exfalso
      push_cast at h
      have hj0 : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      linarith
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : 5 * ((n + 1) / 5) ≤ n + 1 := by omega
    have h2 : n + 1 < 5 * (((n + 1) / 5) + 1) := by omega
    have h1q : (5 : ℚ) * (((n + 1) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
      exact_mod_cast h1
    have h2q : (n : ℚ) + 1 < 5 * ((((n + 1) / 5 : ℕ) : ℚ) + 1) := by
      exact_mod_cast h2
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hrhs : A047256 (n + 1) = ((n + (n + 1) / 5 : ℕ) : ℤ) := by
    simp only [A047256, A047256.P10615447941484584023.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor]
    push_cast
    ring
  have hp : (n : ℤ) < P422626338561197871.f1 (n + (n + 1) / 5) := by
    rw [hf]
    have hnat : n ≤ 5 * ((n + 1) / 5) + 3 := by omega
    have hle_floor : (n : ℤ) + 1 ≤
        ⌊(3 / 2 : ℚ) + 5 * (((n + (n + 1) / 5 : ℕ)) : ℚ) / 6⌋ := by
      apply Int.le_floor.mpr
      push_cast
      have hnatq : (n : ℚ) ≤ 5 * (((n + 1) / 5 : ℕ) : ℚ) + 3 := by
        exact_mod_cast hnat
      linarith
    omega
  have hmin : ∀ j : ℕ, j < n + (n + 1) / 5 →
      ¬ (n : ℤ) < P422626338561197871.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hfloor_le : ((⌊(3 / 2 : ℚ) + 5 * (j : ℚ) / 6⌋ : ℤ) : ℚ) ≤
        (3 / 2 : ℚ) + 5 * (j : ℚ) / 6 := Int.floor_le _
    have hjq1 : (j : ℚ) + 1 ≤ (n : ℚ) + (((n + 1) / 5 : ℕ) : ℚ) := by
      exact_mod_cast hj
    have hdq : 5 * (((n + 1) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
      have hd : 5 * ((n + 1) / 5) ≤ n + 1 := by omega
      exact_mod_cast hd
    have hlt1 : ⌊(3 / 2 : ℚ) + 5 * (j : ℚ) / 6⌋ < (n : ℤ) + 1 := by
      have hq : ((⌊(3 / 2 : ℚ) + 5 * (j : ℚ) / 6⌋ : ℤ) : ℚ) <
          (n : ℚ) + 1 := by linarith
      exact_mod_cast hq
    omega
  have hcount_gen : ∀ t : ℕ,
      (∀ j : ℕ, j < t → ¬ (n : ℤ) < P422626338561197871.f1 j) →
      Nat.count (fun j => (n : ℤ) < P422626338561197871.f1 j) t = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      rw [Nat.count_succ, ih (fun j hj => ht j (by omega))]
      simp [ht t (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P422626338561197871.f1 j)
      (n + (n + 1) / 5) = 0 :=
    hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P422626338561197871.f1 j) 0 =
      n + (n + 1) / 5 := by
    have h : Nat.nth (fun j => (n : ℤ) < P422626338561197871.f1 j)
        (Nat.count (fun j => (n : ℤ) < P422626338561197871.f1 j)
          (n + (n + 1) / 5)) = n + (n + 1) / 5 :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  have ha_nat : P422626338561197871.a n = n + (n + 1) / 5 := by
    simp only [P422626338561197871.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha_nat, hrhs]

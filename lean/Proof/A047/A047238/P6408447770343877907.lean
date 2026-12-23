import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(3, 2*n)/6]` -/
theorem A047238.P6408447770343877907.correct : A047238.P6408447770343877907.Spec := by
  intro n
  set q : ℤ := ⌊(3 * (n : ℚ)) / 2⌋ with hqdef
  set m : ℕ := 2 * q.toNat with hmdef
  have hqnn : 0 ≤ q := by
    rw [hqdef]
    apply Int.floor_nonneg.mpr
    positivity
  have hqcast : ((q.toNat : ℕ) : ℤ) = q := by omega
  have hfloor_le : (q : ℚ) ≤ 3 * (n : ℚ) / 2 := by
    rw [hqdef]
    exact Int.floor_le _
  have hfloor_lt : 3 * (n : ℚ) / 2 < (q : ℚ) + 1 := by
    rw [hqdef]
    exact Int.lt_floor_add_one _
  have h1 : 2 * q.toNat ≤ 3 * n := by
    have hz : 2 * q ≤ 3 * (n : ℤ) := by
      have hq' : ((2 * q : ℤ) : ℚ) ≤ ((3 * (n : ℤ) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq'
    omega
  have h2 : 3 * n ≤ 2 * q.toNat + 1 := by
    have hz : 3 * (n : ℤ) < 2 * q + 2 := by
      have hq' : ((3 * (n : ℤ) : ℤ) : ℚ) < ((2 * q + 2 : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq'
    omega
  have hlor : ∀ j : ℕ, Nat.lor 3 (2 * j) = 4 * (j / 2) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((3 : ℕ) ||| (2 * j)).testBit i = (4 * (j / 2) + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod1 : (2 * j) % 2 = 0 := by omega
        have hmod2 : (4 * (j / 2) + 3) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod1, hmod2]
    | succ i =>
        cases i with
        | zero =>
            simp only [Nat.testBit_succ]
            have hdiv1 : (2 * j) / 2 = j := by omega
            have hdiv2 : (4 * (j / 2) + 3) / 2 = 2 * (j / 2) + 1 := by omega
            have hdiv3 : (3 : ℕ) / 2 = 1 := by decide
            rw [hdiv1, hdiv2, hdiv3]
            have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
            simp [Nat.testBit_zero, Nat.odd_iff, hmod]
        | succ i =>
            simp only [Nat.testBit_succ]
            have hdiv1 : ((2 * j) / 2) / 2 = j / 2 := by omega
            have hdiv2 : ((4 * (j / 2) + 3) / 2) / 2 = j / 2 := by omega
            have hdiv3 : ((3 : ℕ) / 2) / 2 = 0 := by decide
            rw [hdiv1, hdiv2, hdiv3]
            simp
  have hpm : (n : ℚ) < P6408447770343877907.f1 m := by
    have h6 : 6 * n < Nat.lor 3 (2 * m) := by
      rw [hlor m]
      omega
    show (n : ℚ) < ((Nat.lor 3 (2 * m) : ℚ) / 6)
    have h6q : (6 : ℚ) * (n : ℚ) < (Nat.lor 3 (2 * m) : ℚ) := by
      exact_mod_cast h6
    linarith
  have hnot : ∀ j < m, ¬ (n : ℚ) < P6408447770343877907.f1 j := by
    intro j hj hjlt
    have hle : Nat.lor 3 (2 * j) ≤ 6 * n := by
      rw [hlor j]
      omega
    have hjlt' : (n : ℚ) < ((Nat.lor 3 (2 * j) : ℚ) / 6) := hjlt
    have hleq : (Nat.lor 3 (2 * j) : ℚ) ≤ 6 * (n : ℚ) := by
      exact_mod_cast hle
    linarith
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P6408447770343877907.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P6408447770343877907.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P6408447770343877907.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P6408447770343877907.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P6408447770343877907.f1 j) m = 0 :=
    hcount_gen _ hnot
  have hnth : SequenceMachineLib.nth (fun j => (n : ℚ) < P6408447770343877907.f1 j) 0 = m := by
    rw [SequenceMachineLib.nth_eq, ← hcount]
    exact Nat.nth_count hpm
  have ha : P6408447770343877907.a n = m := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P6408447770343877907.f1 j) 0 = m
    exact hnth
  rw [ha]
  have hrhs : A047238 (n + 1) = 2 * q := by
    show 2 * ⌊(3 * (n : ℚ)) / 2⌋ = 2 * q
    rw [hqdef]
  rw [hrhs, hmdef]
  push_cast
  rw [hqcast]

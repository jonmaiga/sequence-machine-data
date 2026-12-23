import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(4*(n+1)/7)]` -/
theorem A047329.P11318845001708929926.correct : A047329.P11318845001708929926.Spec := by
  intro n
  set m : ℕ := (7 * (n + 1) - 1) / 4 with hmdef
  have hrec : ∀ k, 5 ≤ k →
      A047329.P9670378678923019251.a k =
        A047329.P9670378678923019251.a (k - 1) +
        A047329.P9670378678923019251.a (k - 4) -
        A047329.P9670378678923019251.a (k - 5) := by
    intro k hk
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 3, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
    simp only [A047329.P9670378678923019251.a]
    rw [h]
    simp [h1, h4, h5]
  have hB : ∀ k, A047329.P9670378678923019251.a k =
      (((7 * (k + 1) - 1) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k <;>
          simp [A047329.P9670378678923019251.a, SequenceMachineLib.rec_of_lt]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
        have harith : (7 * (m + 5 + 1) - 1) / 4 + (7 * (m + 1) - 1) / 4 =
            (7 * (m + 4 + 1) - 1) / 4 + (7 * (m + 1 + 1) - 1) / 4 := by
          have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
          rcases hmod with h | h | h | h <;> omega
        have hcast : (((7 * (m + 5 + 1) - 1) / 4 : ℕ) : ℤ) +
            (((7 * (m + 1) - 1) / 4 : ℕ) : ℤ) =
            (((7 * (m + 4 + 1) - 1) / 4 : ℕ) : ℤ) +
            (((7 * (m + 1 + 1) - 1) / 4 : ℕ) : ℤ) := by
          exact_mod_cast harith
        have h1 : m + 5 - 1 = m + 4 := by omega
        have h4 : m + 5 - 4 = m + 1 := by omega
        have h5 : m + 5 - 5 = m := by omega
        rw [hrec (m + 5) (by omega), h1, h4, h5, ih (m + 4) (by omega),
          ih (m + 1) (by omega), ih m (by omega)]
        linarith [hcast]
  have key : ∀ j : ℕ, ((n : ℤ) < P11318845001708929926.f1 j) ↔
      7 * (n + 1) ≤ 4 * (j + 1) := by
    intro j
    have hf : P11318845001708929926.f1 j =
        ⌊4 * ((j : ℚ) + 1) / 7⌋ := by
      simp [P11318845001708929926.f1]
    have hstep : ((n : ℤ) < P11318845001708929926.f1 j) ↔
        ((n : ℚ) + 1 ≤ 4 * ((j : ℚ) + 1) / 7) := by
      rw [hf]
      constructor
      · intro h
        have hle : n + 1 ≤ ⌊4 * ((j : ℚ) + 1) / 7⌋ := by omega
        have hle' := Int.le_floor.mp hle
        push_cast at hle'
        exact hle'
      · intro h
        have hle : n + 1 ≤ ⌊4 * ((j : ℚ) + 1) / 7⌋ := by
          apply Int.le_floor.mpr
          push_cast
          exact h
        omega
    have hrat : ((n : ℚ) + 1 ≤ 4 * ((j : ℚ) + 1) / 7) ↔
        7 * (n + 1) ≤ 4 * (j + 1) := by
      constructor
      · intro h
        have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((4 * (j + 1) : ℕ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast hq
      · intro h
        have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((4 * (j + 1) : ℕ) : ℚ) := by
          exact_mod_cast h
        push_cast at hq
        linarith
    exact hstep.trans hrat
  have hmge : 7 * (n + 1) ≤ 4 * (m + 1) := by omega
  have hmlt : 4 * m < 7 * (n + 1) := by omega
  have hps : (n : ℤ) < P11318845001708929926.f1 m := (key m).mpr hmge
  have hmin : ∀ j < m, ¬ (n : ℤ) < P11318845001708929926.f1 j := by
    intro j hj hjp
    rw [key j] at hjp
    omega
  have hcount0 : ∀ k : ℕ, (∀ j < k, ¬ (n : ℤ) < P11318845001708929926.f1 j) →
      Nat.count (fun j => (n : ℤ) < P11318845001708929926.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, if_neg (hk k (Nat.lt_succ_self k)),
        ih (fun j hj => hk j (Nat.lt_succ_of_lt hj)), add_zero]
  have hcount : Nat.count (fun j => (n : ℤ) < P11318845001708929926.f1 j) m = 0 :=
    hcount0 m hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P11318845001708929926.f1 j)
      (Nat.count (fun j => (n : ℤ) < P11318845001708929926.f1 j) m) = m :=
    Nat.nth_count hps
  rw [hcount] at hnth
  have ha : P11318845001708929926.a n = m := by
    simp only [P11318845001708929926.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth]
  have hRHS : A047329 (n + 1) = (m : ℤ) := by
    simp only [A047329, Nat.add_sub_cancel]
    rw [hB n, ← hmdef]
  rw [ha, hRHS]

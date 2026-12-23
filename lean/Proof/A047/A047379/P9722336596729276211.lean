import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-fp[or(3, n)]/4` -/
theorem A047379.P9722336596729276211.correct : A047379.P9722336596729276211.Spec := by
  intro n
  have hfloor_gen : ∀ q r : ℕ, r < 4 →
      ⌊((7 * (((4 * q + r : ℕ) : ℤ) + 1) : ℤ) - 5 : ℚ) / 4⌋ =
        (if r = 3 then 7 * (q : ℤ) + 5 else 7 * (q : ℤ) + 2 * (r : ℤ)) := by
    intro q r hr
    by_cases h : r = 3
    · rw [if_pos h, Int.floor_eq_iff]
      push_cast
      have hrq : (r : ℚ) = 3 := by exact_mod_cast h
      constructor <;> linarith
    · rw [if_neg h, Int.floor_eq_iff]
      push_cast
      have hrle : r ≤ 2 := by omega
      have hrq : (r : ℚ) ≤ 2 := by exact_mod_cast hrle
      have hrnn : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg _
      constructor <;> linarith
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hlor : ∀ j : ℕ, Nat.lor 3 j = 4 * (j / 4) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((3 : ℕ) ||| j).testBit i = (4 * (j / 4) + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (4 * (j / 4) + 3) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        cases i with
        | zero =>
            have hmod : ((4 * (j / 4) + 3) / 2) % 2 = 1 := by omega
            simp [Nat.testBit_zero, hmod]
        | succ i =>
            simp only [Nat.testBit_succ]
            have h1 : (4 * (j / 4) + 3) / 2 / 2 = j / 4 := by omega
            have h2 : j / 2 / 2 = j / 4 := by omega
            rw [h1, h2]
            simp
  have hp : ∀ j : ℕ, (4 * q + r < P9722336596729276211.f1 j) ↔
      4 * q + r < 4 * (j / 4) + 3 := by
    intro j
    simp only [P9722336596729276211.f1, SequenceMachineLib.memo_apply]
    rw [hlor j]
  have hm_p : 4 * q + r < P9722336596729276211.f1
      (if r = 3 then 4 * q + r + 1 else 4 * q) := by
    rw [hp]
    by_cases h : r = 3
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      omega
  have hm_not : ∀ j : ℕ, j < (if r = 3 then 4 * q + r + 1 else 4 * q) →
      ¬ (4 * q + r < P9722336596729276211.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    by_cases h : r = 3
    · rw [if_pos h] at hj
      omega
    · rw [if_neg h] at hj
      omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ (4 * q + r < P9722336596729276211.f1 j)) →
      Nat.count (fun j => 4 * q + r < P9722336596729276211.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ (4 * q + r < P9722336596729276211.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ (4 * q + r < P9722336596729276211.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => 4 * q + r < P9722336596729276211.f1 j)
      (if r = 3 then 4 * q + r + 1 else 4 * q) = 0 :=
    hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => 4 * q + r < P9722336596729276211.f1 j) 0 =
      (if r = 3 then 4 * q + r + 1 else 4 * q) := by
    have h := Nat.nth_count
      (p := fun j => 4 * q + r < P9722336596729276211.f1 j) hm_p
    rw [hcount] at h
    exact h
  simp only [P9722336596729276211.a, A047379,
    P17549480005259058231.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [SequenceMachineLib.nth_eq, hnth, hfloor_gen q r hr]
  by_cases h3 : r = 3
  · rw [if_pos h3, if_pos h3]
    push_cast
    have hrq : (r : ℚ) = 3 := by exact_mod_cast h3
    linarith
  · rw [if_neg h3, if_neg h3]
    push_cast
    linarith

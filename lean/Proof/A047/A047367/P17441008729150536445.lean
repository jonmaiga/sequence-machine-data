import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[fp[round(2*n/7)]]` -/
theorem A047367.P17441008729150536445.correct : A047367.P17441008729150536445.Spec := by
  classical
  have hf2 : ∀ j : ℕ, P17441008729150536445.f2 j =
      ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ := by
    intro j
    have hnn : (0 : ℚ) ≤ 2 * (j : ℚ) / 7 := by positivity
    simp only [P17441008729150536445.f2, SequenceMachineLib.memo_apply,
      SequenceMachineLib.roundAway, if_pos hnn]
  have hf2iff : ∀ n j : ℕ, (n : ℤ) < P17441008729150536445.f2 j ↔
      7 * (2 * n + 1) ≤ 4 * j := by
    intro n j
    rw [hf2 j]
    have hcast : (((n : ℤ) + 1 : ℤ) : ℚ) = (n : ℚ) + 1 := by
      push_cast
      ring
    have h1 : (n : ℤ) < ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ ↔
        (((n : ℤ) + 1 : ℤ) : ℚ) ≤ 2 * (j : ℚ) / 7 + 1 / 2 := by
      constructor
      · intro h
        have hle : (n : ℤ) + 1 ≤ ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ := by omega
        exact Int.le_floor.mp hle
      · intro h
        have hle : (n : ℤ) + 1 ≤ ⌊2 * (j : ℚ) / 7 + 1 / 2⌋ :=
          Int.le_floor.mpr h
        omega
    rw [h1, hcast]
    constructor
    · intro h
      have h' : 7 * (2 * (n : ℚ) + 1) ≤ 4 * (j : ℚ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : 7 * (2 * (n : ℚ) + 1) ≤ 4 * (j : ℚ) := by
        exact_mod_cast h
      linarith
  have hf1 : ∀ n : ℕ, P17441008729150536445.f1 n = (14 * n + 10) / 4 := by
    intro n
    have hp_c : (n : ℤ) < P17441008729150536445.f2 ((14 * n + 10) / 4) := by
      rw [hf2iff n ((14 * n + 10) / 4)]
      omega
    have hgen : ∀ m : ℕ, m ≤ (14 * n + 10) / 4 →
        Nat.count (fun j => (n : ℤ) < P17441008729150536445.f2 j) m = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hpm : ¬ ((n : ℤ) < P17441008729150536445.f2 m) := by
          rw [hf2iff n m]
          omega
        simp [Nat.count_succ, ih (by omega), hpm]
    have hcount0 :
        Nat.count (fun j => (n : ℤ) < P17441008729150536445.f2 j)
          ((14 * n + 10) / 4) = 0 :=
      hgen ((14 * n + 10) / 4) le_rfl
    have hnth0 :
        Nat.nth (fun j => (n : ℤ) < P17441008729150536445.f2 j) 0 =
          (14 * n + 10) / 4 := by
      have h := Nat.nth_count
        (p := fun j => (n : ℤ) < P17441008729150536445.f2 j) hp_c
      rw [hcount0] at h
      exact h
    simp only [P17441008729150536445.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth0
  have hiff : ∀ x : ℕ, (∀ j, P17441008729150536445.f1 j ≠ x) ↔
      x % 7 ≠ 2 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 7))
        rw [hf1]
        omega
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hf1]
        omega
    · intro hx j hj
      rw [hf1] at hj
      have hdisj : x % 7 = 2 ∨ x % 7 = 6 := by
        by_cases hjp : j % 2 = 0
        · left
          omega
        · right
          omega
      have hx1 := hx.1
      have hx2 := hx.2
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P17441008729150536445.f1 j ≠ x) m =
        m - (m / 7 + (m + 4) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases h2 : m % 7 = 2
      · have hp : ¬ (∀ j, P17441008729150536445.f1 j ≠ m) :=
          fun h => ((hiff m).mp h).1 h2
        rw [if_neg hp]
        omega
      by_cases h6 : m % 7 = 6
      · have hp : ¬ (∀ j, P17441008729150536445.f1 j ≠ m) :=
          fun h => ((hiff m).mp h).2 h6
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P17441008729150536445.f1 j ≠ m :=
          (hiff m).mpr ⟨h2, h6⟩
        rw [if_pos hp]
        omega
  intro n
  have hp_g : ∀ j, P17441008729150536445.f1 j ≠ (7 * n + 1) / 5 := by
    apply (hiff ((7 * n + 1) / 5)).mpr
    constructor <;> omega
  have hcount_g :
      Nat.count (fun x : ℕ => ∀ j, P17441008729150536445.f1 j ≠ x)
        ((7 * n + 1) / 5) = n := by
    have hmmod := (hiff ((7 * n + 1) / 5)).mp hp_g
    have hm2 : ((7 * n + 1) / 5) % 7 ≠ 2 := hmmod.1
    have hm6 : ((7 * n + 1) / 5) % 7 ≠ 6 := hmmod.2
    have hmcases : ((7 * n + 1) / 5) % 7 = 0 ∨ ((7 * n + 1) / 5) % 7 = 1 ∨
        ((7 * n + 1) / 5) % 7 = 3 ∨ ((7 * n + 1) / 5) % 7 = 4 ∨
        ((7 * n + 1) / 5) % 7 = 5 := by omega
    have hn5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨
        n % 5 = 4 := by omega
    rw [hcount]
    rcases hmcases with hm | hm | hm | hm | hm <;>
      rcases hn5 with hn | hn | hn | hn | hn <;> omega
  have ha : P17441008729150536445.a n = (7 * n + 1) / 5 := by
    have hnth :
        Nat.nth (fun x : ℕ => ∀ j, P17441008729150536445.f1 j ≠ x) n =
          (7 * n + 1) / 5 := by
      have h := Nat.nth_count
        (p := fun x : ℕ => ∀ j, P17441008729150536445.f1 j ≠ x) hp_g
      rw [hcount_g] at h
      exact h
    simp only [P17441008729150536445.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047367 (n + 1) = ⌊(7 * (n : ℚ) + 1) / 5⌋ := by rfl
  have hfloor : ⌊(7 * (n : ℚ) + 1) / 5⌋ = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hle1 : ((7 * n + 1) / 5) * 5 ≤ 7 * n + 1 := by omega
    have hle2 : 7 * n + 1 < (((7 * n + 1) / 5) + 1) * 5 := by omega
    constructor
    · have h1 : (((7 * n + 1) / 5 : ℕ) : ℚ) * 5 ≤ 7 * (n : ℚ) + 1 := by
        exact_mod_cast hle1
      simp only [Int.cast_natCast]
      linarith
    · have h2 : 7 * (n : ℚ) + 1 <
          ((((7 * n + 1) / 5 : ℕ) : ℚ) + 1) * 5 := by
        exact_mod_cast hle2
      simp only [Int.cast_natCast]
      linarith
  rw [ha, hRHS, hfloor]

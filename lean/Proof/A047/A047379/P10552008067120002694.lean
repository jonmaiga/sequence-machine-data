import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(4*(n+2)/7)]` -/
theorem A047379.P10552008067120002694.correct : A047379.P10552008067120002694.Spec := by
  intro n
  set m : ℕ := (7 * (n + 1) - 5) / 4 with hmdef
  have hm1 : 4 * m ≤ 7 * (n + 1) - 5 := by
    rw [hmdef]
    omega
  have hm2 : 7 * (n + 1) - 5 < 4 * (m + 1) := by
    rw [hmdef]
    omega
  have hm1z : 4 * (m : ℤ) ≤ 7 * ((n : ℤ) + 1) - 5 := by omega
  have hm2z : 7 * ((n : ℤ) + 1) - 5 < 4 * ((m : ℤ) + 1) := by omega
  have hm1q : (4 : ℚ) * (m : ℚ) ≤ 7 * ((n : ℚ) + 1) - 5 := by exact_mod_cast hm1z
  have hm2q : 7 * ((n : ℚ) + 1) - 5 < 4 * ((m : ℚ) + 1) := by exact_mod_cast hm2z
  have key : ∀ j : ℕ, ((n : ℤ) < P10552008067120002694.f1 j) ↔
      7 * (n + 1) ≤ 4 * (j + 2) := by
    intro j
    have hf : P10552008067120002694.f1 j = ⌊(4 * ((j : ℚ) + 2)) / 7⌋ := by
      simp [P10552008067120002694.f1]
    rw [hf]
    have hstep : ((n : ℤ) < ⌊(4 * ((j : ℚ) + 2)) / 7⌋) ↔
        ((n : ℚ) + 1 ≤ (4 * ((j : ℚ) + 2)) / 7) := by
      constructor
      · intro hlt
        have hle : (n : ℤ) + 1 ≤ ⌊(4 * ((j : ℚ) + 2)) / 7⌋ := by omega
        rw [Int.le_floor] at hle
        push_cast at hle
        linarith [hle]
      · intro hle
        have hle2 : (n : ℤ) + 1 ≤ ⌊(4 * ((j : ℚ) + 2)) / 7⌋ := by
          rw [Int.le_floor]
          push_cast
          linarith [hle]
        omega
    rw [hstep]
    constructor
    · intro h
      have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((4 * (j + 2) : ℕ) : ℚ) := by
        push_cast
        push_cast at h
        linarith [h]
      exact_mod_cast hq
    · intro h
      have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((4 * (j + 2) : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq
      push_cast
      linarith [hq]
  have hps : (n : ℤ) < P10552008067120002694.f1 m := by
    apply (key m).mpr
    omega
  have hmin : ∀ j < m, ¬ (n : ℤ) < P10552008067120002694.f1 j := by
    intro j hj hjp
    rw [key j] at hjp
    omega
  have hcount0 : ∀ k : ℕ, (∀ j < k, ¬ (n : ℤ) < P10552008067120002694.f1 j) →
      Nat.count (fun j => (n : ℤ) < P10552008067120002694.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, if_neg (hk k (Nat.lt_succ_self k)),
        ih (fun j hj => hk j (Nat.lt_succ_of_lt hj)), add_zero]
  have hcount : Nat.count (fun j => (n : ℤ) < P10552008067120002694.f1 j) m = 0 :=
    hcount0 m hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P10552008067120002694.f1 j)
      (Nat.count (fun j => (n : ℤ) < P10552008067120002694.f1 j) m) = m :=
    Nat.nth_count hps
  rw [hcount] at hnth
  have ha : P10552008067120002694.a n = m := by
    simp only [P10552008067120002694.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth]
  have hRHS : A047379 (n + 1) = (m : ℤ) := by
    simp only [A047379, A047379.P17549480005259058231.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hm1q, hm2q]
  rw [ha, hRHS]

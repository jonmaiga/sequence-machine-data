import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-1)]` with `a(0)=6` -/
theorem A047368.P10091932515092991048.correct : A047368.P10091932515092991048.Spec := by
  classical
  have hf1_zero : P10091932515092991048.f1 0 = 6 := by
    have h0 := SequenceMachineLib.rec_of_lt ([6] : List ℕ) (fun n f => 7 + f (n - 1)) (n := 0) (by simp)
    unfold P10091932515092991048.f1
    rw [h0]
    simp
  have hf1_succ : ∀ n, P10091932515092991048.f1 (n + 1) = 7 + P10091932515092991048.f1 n := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([6] : List ℕ) (fun n f => 7 + f (n - 1)) (n := n + 1) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold P10091932515092991048.f1
    rw [hrec]
    simp
  have hf1_formula : ∀ n, P10091932515092991048.f1 n = 6 + 7 * n := by
    intro n
    induction n with
    | zero => simpa using hf1_zero
    | succ n ih =>
      rw [hf1_succ n, ih]
      ring
  have hp_iff : ∀ x, (∀ j, P10091932515092991048.f1 j ≠ x) ↔ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 7)
      rw [hf1_formula]
      omega
    · intro hx j hj
      rw [hf1_formula j] at hj
      apply hx
      omega
  have hcount : ∀ m, Nat.count (fun x => ∀ j, P10091932515092991048.f1 j ≠ x) m = m - m / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 6
      · have hpm : ¬ (∀ j, P10091932515092991048.f1 j ≠ m) := by
          intro hp
          exact (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P10091932515092991048.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hb_count : ∀ n, Nat.count (fun x => ∀ j, P10091932515092991048.f1 j ≠ x) (7 * n / 6) = n := by
    intro n
    rw [hcount]
    omega
  have hp_b : ∀ n, ∀ j, P10091932515092991048.f1 j ≠ (7 * n / 6) := by
    intro n
    exact (hp_iff _).mpr (by omega)
  have hnth : ∀ n, Nat.nth (fun x => ∀ j, P10091932515092991048.f1 j ≠ x) n = 7 * n / 6 := by
    intro n
    have h : Nat.nth (fun x => ∀ j, P10091932515092991048.f1 j ≠ x) (Nat.count (fun x => ∀ j, P10091932515092991048.f1 j ≠ x) (7 * n / 6)) = 7 * n / 6 := Nat.nth_count (hp_b n)
    rw [hb_count n] at h
    exact h
  intro n
  have ha_eq : P10091932515092991048.a n = 7 * n / 6 := by
    unfold P10091932515092991048.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  unfold A047368
  rw [show n + 1 - 1 = n by omega]
  unfold A047368.P644137771034393929.a
  simp only [SequenceMachineLib.memo_apply]
  rw [ha_eq]
  have hcast : (7 * (n : ℚ)) / 6 = (((7 * n : ℕ) : ℚ) / ((6 : ℕ) : ℚ)) := by simp
  rw [hcast]
  symm
  rw [Int.floor_eq_iff]
  have h1 : 6 * (7 * n / 6) ≤ 7 * n := by omega
  have h2 : 7 * n < 6 * (7 * n / 6 + 1) := by omega
  have h1q : ((6 * (7 * n / 6) : ℕ) : ℚ) ≤ ((7 * n : ℕ) : ℚ) := by exact_mod_cast h1
  have h2q : ((7 * n : ℕ) : ℚ) < ((6 * (7 * n / 6 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
  push_cast at h1q h2q
  simp only [Int.cast_natCast]
  constructor
  · push_cast
    linarith
  · push_cast
    linarith

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=2, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047362.P5139148328514995433.correct : A047362.P5139148328514995433.Spec := by
  unfold P5139148328514995433.Spec
  intro n
  have hf0 : P5139148328514995433.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (0 : ℕ) < ([2, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf1 : P5139148328514995433.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (1 : ℕ) < ([2, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf2 : P5139148328514995433.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (2 : ℕ) < ([2, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf3 : P5139148328514995433.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (3 : ℕ) < ([2, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf4 : P5139148328514995433.f1 4 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) (show (4 : ℕ) < ([2, 1, 1, 1, 4] : List ℕ).length by decide)
    exact h
  have hf : ∀ k : ℕ, P5139148328514995433.f1 k = if k = 0 then 2 else if k % 4 = 0 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk5 : k < 5
        · interval_cases k <;> simp [hf0, hf1, hf2, hf3, hf4]
        · have hk5' : 5 ≤ k := by omega
          have hstep : P5139148328514995433.f1 k = P5139148328514995433.f1 (k - 4) := by
            have h := SequenceMachineLib.rec_of_le ([2, 1, 1, 1, 4] : List ℕ) (fun n f1 => f1 (n - 4)) hk5'
            simp [show k - 4 < k by omega] at h
            exact h
          have ihk := ih (k - 4) (by omega)
          rw [hstep, ihk]
          have hmod : (k - 4) % 4 = k % 4 := by omega
          have hk0 : k ≠ 0 := by omega
          have hk40 : k - 4 ≠ 0 := by omega
          simp [hk0, hk40, hmod]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    have hm : m = 4 * (m / 4) + m % 4 := by omega
    have hr : m % 4 < 4 := by omega
    have hmQ : (m : ℚ) = 4 * ((m / 4 : ℕ) : ℚ) + ((m % 4 : ℕ) : ℚ) := by exact_mod_cast hm
    have hrQ : ((m % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hr
    have hr0Q : (0 : ℚ) ≤ ((m % 4 : ℕ) : ℚ) := Nat.cast_nonneg _
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hmain : ∀ n : ℕ, (P5139148328514995433.a n : ℤ) = (n + 2 : ℤ) + 3 * ⌊(n : ℚ) / 4⌋ := by
    intro n
    induction n with
    | zero =>
        have ha0 : P5139148328514995433.a 0 = P5139148328514995433.f1 0 := by
          simp [P5139148328514995433.a]
        rw [ha0, hf0]
        simp
    | succ n ih =>
        have ha_succ : P5139148328514995433.a (n + 1) = P5139148328514995433.a n + P5139148328514995433.f1 (n + 1) := by
          simp only [P5139148328514995433.a, SequenceMachineLib.memo_apply]
          rw [show n + 1 + 1 = (n + 1) + 1 by omega, Finset.sum_range_succ]
        have haZ : (P5139148328514995433.a (n + 1) : ℤ) = (P5139148328514995433.a n : ℤ) + (P5139148328514995433.f1 (n + 1) : ℤ) := by
          rw [ha_succ]
          push_cast
          ring
        rw [haZ, ih, hf (n + 1), hfloor (n + 1), hfloor n]
        have hn1 : n + 1 ≠ 0 := by omega
        by_cases hd : (n + 1) % 4 = 0
        · have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
          rw [hdiv]
          simp [hd, hn1]
          push_cast
          ring
        · have hdiv : (n + 1) / 4 = n / 4 := by omega
          rw [hdiv]
          simp [hd, hn1]
          push_cast
          ring
  rw [hmain n]
  simp only [A047362, A047362.P986576239208204357.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]

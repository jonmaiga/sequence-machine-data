import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[7-a(n-1)]/3)` with `a(0)=2, a(1)=3` -/
theorem A047310.P1120682134251046293.correct : A047310.P1120682134251046293.Spec := by
  show ∀ n, P1120682134251046293.a n = A047310 (n + 1)
  intro n
  have h0 : P1120682134251046293.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3] (fun n f1 => 7 - f1 (n - 1)) (n := 0) (by simp)
    simpa [P1120682134251046293.f1] using h
  have h1 : P1120682134251046293.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2, 3] (fun n f1 => 7 - f1 (n - 1)) (n := 1) (by simp)
    simpa [P1120682134251046293.f1] using h
  have hrec : ∀ k : ℕ, 2 ≤ k → P1120682134251046293.f1 k = 7 - P1120682134251046293.f1 (k - 1) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2, 3] (fun n f1 => 7 - f1 (n - 1)) hk
    have hk1 : k - 1 < k := by omega
    simpa [P1120682134251046293.f1, hk1] using h
  have hfpair : ∀ m : ℕ,
      P1120682134251046293.f1 m = (if m = 0 then 2 else if m % 2 = 0 then 4 else 3) ∧
      P1120682134251046293.f1 (m + 1) = (if m + 1 = 0 then 2 else if (m + 1) % 2 = 0 then 4 else 3) := by
    intro m
    induction m with
    | zero =>
        simp [h0, h1]
    | succ m ih =>
        obtain ⟨ih0, ih1⟩ := ih
        refine ⟨ih1, ?_⟩
        have hr := hrec (m + 2) (by omega)
        rw [show m + 2 - 1 = m + 1 by omega] at hr
        have hr' : P1120682134251046293.f1 (m + 1 + 1) = 7 - P1120682134251046293.f1 (m + 1) := hr
        show P1120682134251046293.f1 (m + 1 + 1) =
          (if m + 1 + 1 = 0 then 2 else if (m + 1 + 1) % 2 = 0 then 4 else 3)
        rw [hr', ih1]
        by_cases hp : (m + 1) % 2 = 0
        · have hp2 : (m + 1 + 1) % 2 ≠ 0 := by omega
          simp [show m + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega, hp, hp2]
        · have hp2 : (m + 1 + 1) % 2 = 0 := by omega
          simp [show m + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega, hp, hp2]
  have hf : ∀ m : ℕ, P1120682134251046293.f1 m =
      (if m = 0 then 2 else if m % 2 = 0 then 4 else 3) := fun m => (hfpair m).1
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P1120682134251046293.f1 j =
      2 + 3 * (n : ℤ) + ((n / 2 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
        simp [h0]
    | succ n ih =>
        show (∑ j ∈ Finset.range (n + 1 + 1), P1120682134251046293.f1 j) =
          2 + 3 * ((n + 1 : ℕ) : ℤ) + (((n + 1) / 2 : ℕ) : ℤ)
        rw [Finset.sum_range_succ, ih, hf (n + 1)]
        by_cases hp : (n + 1) % 2 = 0
        · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
          rw [if_neg (show n + 1 ≠ 0 by omega), if_pos hp, hdiv]
          push_cast
          ring
        · have hdiv : (n + 1) / 2 = n / 2 := by omega
          rw [if_neg (show n + 1 ≠ 0 by omega), if_neg hp, hdiv]
          push_cast
          ring
  have hfloor3 : ∀ s : ℤ, ⌊(s : ℚ) / 3⌋ = s / 3 := by
    intro s
    rw [Int.floor_eq_iff]
    have hle : 3 * (s / 3) ≤ s := by omega
    have hlt : s < 3 * (s / 3 + 1) := by omega
    have h1q : ((3 * (s / 3) : ℤ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast hle
    have h2q : (s : ℚ) < ((3 * (s / 3 + 1) : ℤ) : ℚ) := by exact_mod_cast hlt
    push_cast at h1q h2q
    constructor <;> linarith
  have hfloor6 : ∀ s : ℤ, ⌊(s : ℚ) / 6⌋ = s / 6 := by
    intro s
    rw [Int.floor_eq_iff]
    have hle : 6 * (s / 6) ≤ s := by omega
    have hlt : s < 6 * (s / 6 + 1) := by omega
    have h1q : ((6 * (s / 6) : ℤ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast hle
    have h2q : (s : ℚ) < ((6 * (s / 6 + 1) : ℤ) : ℚ) := by exact_mod_cast hlt
    push_cast at h1q h2q
    constructor <;> linarith
  have ha : P1120682134251046293.a n =
      ⌊((∑ j ∈ Finset.range (n + 1), P1120682134251046293.f1 j : ℤ) : ℚ) / 3⌋ := by
    simp [P1120682134251046293.a]
  have hb : A047310 (n + 1) = (n + 1 : ℤ) + ⌊((n : ℤ) - 2 : ℚ) / 6⌋ := by
    simp [A047310, A047310.P10678796183830068591.a]
  have harg : ((n : ℤ) - 2 : ℚ) = (((n : ℤ) - 2 : ℤ) : ℚ) := by
    simp only [Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
  by_cases hp : n % 2 = 0
  · have hn2 : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by
      have hnn : n = 2 * (n / 2) := by omega
      exact_mod_cast hnn
    rw [ha, hsum n, hfloor3, hb, harg, hfloor6, hn2]
    omega
  · have hp1 : n % 2 = 1 := by omega
    have hn2 : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by
      have hnn : n = 2 * (n / 2) + 1 := by omega
      exact_mod_cast hnn
    rw [ha, hsum n, hfloor3, hb, harg, hfloor6, hn2]
    omega

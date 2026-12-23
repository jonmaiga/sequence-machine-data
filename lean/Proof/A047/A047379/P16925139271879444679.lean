import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-floor(∑[and(1, n)/2])` -/
theorem A047379.P16925139271879444679.correct : A047379.P16925139271879444679.Spec := by
  intro n
  have hland : ∀ j : ℕ, Nat.land 1 j = j % 2 := by
    intro j
    show (1 &&& j) = j % 2
    first
      | exact Nat.one_land j
      | omega
      | (rw [Nat.land_comm]; exact Nat.land_one j)
      | simp
  have hf : ∀ j : ℕ, P16925139271879444679.f1 j = (((j % 2 : ℕ) : ℚ)) / 2 := by
    intro j
    simp only [P16925139271879444679.f1, SequenceMachineLib.memo_apply, hland j]
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P16925139271879444679.f1 j =
      (((n + 1) / 2 : ℕ) : ℚ) / 2 := by
    intro n
    induction n with
    | zero =>
        simp [hf]
    | succ k ih =>
        have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 + (k + 1) % 2 := by omega
        rw [Finset.sum_range_succ, ih, hf (k + 1), hdiv]
        push_cast
        ring
  have hfloor2 : ∀ m : ℕ, ⌊(m : ℚ) / 2⌋ = ((m / 2 : ℕ) : ℤ) := by
    intro m
    have hdecompℕ : m / 2 * 2 + m % 2 = m := by omega
    have hmodℕ : m % 2 < 2 := by omega
    have hcast : ((m / 2 : ℕ) : ℚ) * 2 + ((m % 2 : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast hdecompℕ
    have hmodQ : ((m % 2 : ℕ) : ℚ) < 2 := by exact_mod_cast hmodℕ
    have hmodnn : (0 : ℚ) ≤ ((m % 2 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hfloor4 : ∀ m : ℕ, ⌊(m : ℚ) / 4⌋ = ((m / 4 : ℕ) : ℤ) := by
    intro m
    have hdecompℕ : m / 4 * 4 + m % 4 = m := by omega
    have hmodℕ : m % 4 < 4 := by omega
    have hcast : ((m / 4 : ℕ) : ℚ) * 4 + ((m % 4 : ℕ) : ℚ) = (m : ℚ) := by
      exact_mod_cast hdecompℕ
    have hmodQ : ((m % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hmodℕ
    have hmodnn : (0 : ℚ) ≤ ((m % 4 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have htarget : ∀ n : ℕ, A047379 (n + 1) = (((7 * n + 2) / 4 : ℕ) : ℤ) := by
    intro n
    have hn : n + 1 - 1 = n := by omega
    simp only [A047379, A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, hn]
    convert hfloor4 (7 * n + 2) using 1
    push_cast
    ring
  rw [htarget n]
  simp only [P16925139271879444679.a, SequenceMachineLib.memo_apply, hsum n,
    hfloor2 ((n + 1) / 2)]
  omega

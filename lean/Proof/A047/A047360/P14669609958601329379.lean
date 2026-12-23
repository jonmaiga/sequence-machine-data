import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(5, xor(3, dr(n)))]` -/
theorem A047360.P14669609958601329379.correct : A047360.P14669609958601329379.Spec := by
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = (((k / 3 : ℕ) : ℤ)) := by
    intro k
    have h1 : 3 * (k / 3) ≤ k := by omega
    have h2 : k < 3 * (k / 3 + 1) := by omega
    have h1Q : (3 : ℚ) * ((k / 3 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast h1
    have h2Q : (k : ℚ) < (3 : ℚ) * (((k / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hf1 : ∀ j : ℕ, j ≠ 0 → P14669609958601329379.f1 j = if 3 ∣ j then 5 else 1 := by
    intro j hj
    have hne : (j : ℤ) ≠ 0 := by exact_mod_cast hj
    have hdr : SequenceMachineLib.digitalRoot (j : ℤ) = 1 + (j - 1) % 9 := by
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne]
      simp
    simp only [P14669609958601329379.f1, SequenceMachineLib.memo_apply, hdr]
    generalize hs_def : (j - 1) % 9 = s
    have hslt : s < 9 := by omega
    interval_cases s <;>
      (first
        | (rw [if_pos (by omega)]; decide)
        | (rw [if_neg (by omega)]; decide))
  have hRHS : ∀ k : ℕ, A047360 (k + 1) = 4 * (((k / 3 : ℕ) : ℤ)) + ((k : ℤ) + 1) := by
    intro k
    have hk1 : A047360 (k + 1) = P1163644791764173806.a k := by
      simp [A047360]
    rw [hk1]
    simp only [P1163644791764173806.a, SequenceMachineLib.memo_apply, hfloor k]
  induction n with
  | zero =>
    rw [hRHS 0]
    have hf0 : P14669609958601329379.f1 0 = 1 := by rfl
    have ha0 : P14669609958601329379.a 0 = 1 := by
      simp only [P14669609958601329379.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_one]
      exact hf0
    rw [ha0]
    norm_num
  | succ m ih =>
    rw [hRHS (m + 1)]
    rw [hRHS m] at ih
    have hsum : P14669609958601329379.a (m + 1) =
        P14669609958601329379.a m + P14669609958601329379.f1 (m + 1) := by
      simp only [P14669609958601329379.a, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ (f := P14669609958601329379.f1) (n := m + 1)]
    rw [hsum, hf1 (m + 1) (by omega)]
    by_cases hdvd : 3 ∣ m + 1
    · rw [if_pos hdvd]
      have hdiv : (m + 1) / 3 = m / 3 + 1 := by omega
      rw [hdiv]
      push_cast
      push_cast at ih
      linarith
    · rw [if_neg hdvd]
      have hdiv : (m + 1) / 3 = m / 3 := by omega
      rw [hdiv]
      push_cast
      push_cast at ih
      linarith

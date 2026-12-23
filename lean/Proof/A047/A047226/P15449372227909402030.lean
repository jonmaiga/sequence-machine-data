import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2-(n^4)%5]-2` -/
theorem A047226.P15449372227909402030.correct : A047226.P15449372227909402030.Spec := by
  intro n
  have hf : ∀ j : ℕ, P15449372227909402030.f1 j = if j % 5 = 0 then 2 else 1 := by
    intro j
    have hpow : j ^ 4 % 5 = (j % 5) ^ 4 % 5 :=
      Nat.ModEq.pow 4 (Nat.mod_modEq j 5).symm
    have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    simp only [P15449372227909402030.f1, SequenceMachineLib.memo_apply]
    rcases hcases with h | h | h | h | h <;> rw [hpow, h] <;> norm_num
  have hfloor_eq : ∀ m : ℕ, ⌊(6 * (m : ℚ)) / 5⌋ = (m : ℤ) + ((m / 5 : ℕ) : ℤ) := by
    intro m
    have hex : ∃ q r : ℕ, m = 5 * q + r ∧ r < 5 :=
      ⟨m / 5, m % 5, (Nat.div_add_mod m 5).symm, Nat.mod_lt m (by norm_num)⟩
    obtain ⟨q, r, hm, hrlt⟩ := hex
    have hq : m / 5 = q := by omega
    rw [hq]
    have hmQ : (m : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hm
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hr5 : (r : ℚ) < 5 := by exact_mod_cast hrlt
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hR : ∀ k : ℕ, A047226 (k + 1) = (k : ℤ) + ((k / 5 : ℕ) : ℤ) := by
    intro k
    simp only [A047226, P11855411915421839156.a, SequenceMachineLib.memo_apply]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    exact hfloor_eq k
  induction n with
  | zero =>
      simp [P15449372227909402030.a, P15449372227909402030.f1, A047226,
        P11855411915421839156.a]
  | succ n ih =>
      have hstep : P15449372227909402030.a (n + 1) =
          P15449372227909402030.a n + P15449372227909402030.f1 (n + 1) := by
        simp only [P15449372227909402030.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ]
        ring
      rw [hstep, ih, hR n, hR (n + 1), hf (n + 1)]
      by_cases hdiv : (n + 1) % 5 = 0
      · rw [if_pos hdiv]
        push_cast
        omega
      · rw [if_neg hdiv]
        push_cast
        omega

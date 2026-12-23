import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(lcm(2, 2*n)+(n-1)/3)` -/
theorem A047349.P10648716878636205916.correct : A047349.P10648716878636205916.Spec := by
  intro n
  have hlcm : Nat.lcm 2 (2 * n) = 2 * n := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (dvd_mul_right 2 n) (dvd_refl _)
    · exact Nat.dvd_lcm_right 2 (2 * n)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    norm_num [P10648716878636205916.a, SequenceMachineLib.memo_apply, SequenceMachineLib.roundAway, A047349, A047349.P15323562708383283295.a, hlcm]
  · obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := by
      refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    subst hn_eq
    have hfloor : ⌊((3 * q + r : ℕ) : ℚ) / 3⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      have hrq : (r : ℚ) < 3 := by exact_mod_cast hr
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
      constructor <;> linarith
    have hx : (0 : ℚ) ≤ ((2 * (3 * q + r) : ℕ) : ℚ) + (((3 * q + r : ℕ) : ℤ) - 1 : ℚ) / 3 := by
      have h1 : (1 : ℚ) ≤ ((3 * q + r : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 3 * q + r by omega)
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
      push_cast at h1 ⊢
      linarith
    simp only [P10648716878636205916.a, SequenceMachineLib.memo_apply, hlcm, A047349, A047349.P15323562708383283295.a, Nat.add_sub_cancel]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hx, hfloor, Int.floor_eq_iff]
    have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hr2 : (r : ℚ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
    push_cast
    constructor <;> linarith

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[6*and(n, n)]` -/
theorem A047253.P5170486614491223471.correct : A047253.P5170486614491223471.Spec := by
  classical
  have hf : ∀ j, P5170486614491223471.f1 j = 6 * j := by
    intro j
    simp only [P5170486614491223471.f1, SequenceMachineLib.memo_apply]
    have hland : Nat.land j j = j := by
      first
        | omega
        | simp
    rw [hland]
  have hiff : ∀ x : ℕ, (∀ j, P5170486614491223471.f1 j ≠ x) ↔ x % 6 ≠ 0 := by
    intro x
    constructor
    · intro hx hx0
      apply hx (x / 6)
      rw [hf]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5170486614491223471.f1 j ≠ x) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 0
      · have hp : ¬ ∀ j, P5170486614491223471.f1 j ≠ m := fun h => ((hiff m).mp h) hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5170486614491223471.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  intro n
  have hfloor : ⌊(n + 5 : ℚ) / 5⌋ = ((n / 5 : ℕ) : ℤ) + 1 := by
    have hgen : ∀ q r : ℕ, r < 5 → ⌊(((5 * q + r : ℕ) : ℚ) + 5) / 5⌋ = ((q : ℤ) + 1) := by
      intro q r hr
      rw [Int.floor_eq_iff]
      have hcast : (((q : ℤ) + 1 : ℤ) : ℚ) = (q : ℚ) + 1 := by simp
      rw [hcast]
      have hrQ : (r : ℚ) < 5 := by exact_mod_cast hr
      have hrge : (0 : ℚ) ≤ (r : ℚ) := by positivity
      have hdecomp : (((5 * q + r : ℕ) : ℚ) + 5) / 5 = (q : ℚ) + 1 + (r : ℚ) / 5 := by push_cast; ring
      rw [hdecomp]
      constructor <;> linarith
    have hn : n = 5 * (n / 5) + n % 5 := by omega
    have h := hgen (n / 5) (n % 5) (Nat.mod_lt n (by norm_num))
    rw [← hn] at h
    exact h
  have hp_cand : ∀ j, P5170486614491223471.f1 j ≠ n + n / 5 + 1 := by
    apply (hiff _).mpr
    omega
  have hcount_cand : Nat.count (fun x : ℕ => ∀ j, P5170486614491223471.f1 j ≠ x) (n + n / 5 + 1) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P5170486614491223471.f1 j ≠ x) n = n + n / 5 + 1 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5170486614491223471.f1 j ≠ x) hp_cand
    rw [hcount_cand] at h
    exact h
  have ha : P5170486614491223471.a n = n + n / 5 + 1 := by
    simp only [P5170486614491223471.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047253 (n + 1) = (((n + n / 5 + 1 : ℕ)) : ℤ) := by
    simp only [A047253]
    rw [show n + 1 - 1 = n by omega]
    simp only [A047253.P308557480160559524.a, SequenceMachineLib.memo_apply]
    rw [hfloor]
    push_cast
    ring
  rw [ha, hRHS]

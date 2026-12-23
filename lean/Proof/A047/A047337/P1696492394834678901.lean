import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+1, (n+2)%7+n]` -/
theorem A047337.P1696492394834678901.correct : A047337.P1696492394834678901.Spec := by
  intro n
  have hpred : (fun j => P1696492394834678901.f1 j < P1696492394834678901.f2 j) =
      (fun j => j % 7 < 5) := by
    funext j
    simp only [P1696492394834678901.f1, P1696492394834678901.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have hm : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
        j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> omega
  have ha : P1696492394834678901.a n =
      Nat.nth (fun j => j % 7 < 5) n := by
    simp only [P1696492394834678901.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 7 →
      Nat.count (fun j => j % 7 < 5) (7 * k + N) =
        5 * k + Nat.count (fun j => j % 7 < 5) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 7 * (k + 1) + N = (7 * k + N) + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm0 : (7 * k + N) % 7 = N % 7 := by omega
      have hm1 : (7 * k + N + 1) % 7 = (N + 1) % 7 := by omega
      have hm2 : (7 * k + N + 1 + 1) % 7 = (N + 1 + 1) % 7 := by omega
      have hm3 : (7 * k + N + 1 + 1 + 1) % 7 = (N + 1 + 1 + 1) % 7 := by omega
      have hm4 : (7 * k + N + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1) % 7 := by omega
      have hm5 : (7 * k + N + 1 + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1 + 1) % 7 := by omega
      have hm6 : (7 * k + N + 1 + 1 + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1 + 1 + 1) % 7 := by omega
      simp only [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => j % 7 < 5) r = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => j % 7 < 5) (7 * q + r) := by
    show (7 * q + r) % 7 < 5
    have hmod : (7 * q + r) % 7 = r := by omega
    rw [hmod]
    exact hr
  have hcount_val : Nat.count (fun j => j % 7 < 5) (7 * q + r) = n := by
    have hc := hcount q r (by omega)
    rw [hoff_count] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => j % 7 < 5) n = 7 * q + r := by
    have h : Nat.nth (fun j => j % 7 < 5)
        (Nat.count (fun j => j % 7 < 5) (7 * q + r)) =
        7 * q + r := Nat.nth_count hp_val
    rwa [hcount_val] at h
  rw [ha, hnth]
  simp only [A047337, A047337.P7049335754857642427.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hrq : (r : ℚ) < 5 := by exact_mod_cast hr
  have hr0q : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  have hnq : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
  have hfloor1 : ⌊(6 * n : ℚ) / 5⌋ = 6 * (q : ℤ) + (r : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> rw [hnq] <;> linarith
  have hfloor2 : ⌊(7 : ℚ) / 6 * (⌊(6 * n : ℚ) / 5⌋ : ℚ)⌋ =
      7 * (q : ℤ) + (r : ℤ) := by
    rw [hfloor1, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hfloor2] <;> push_cast <;> ring

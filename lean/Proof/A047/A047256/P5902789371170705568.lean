import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[C(2, n), (n+2)%6]` -/
theorem A047256.P5902789371170705568.correct : A047256.P5902789371170705568.Spec := by
  unfold P5902789371170705568.Spec
  have hpred : (fun j => P5902789371170705568.f1 j < P5902789371170705568.f2 j) =
      (fun j => j % 6 ≠ 4) := by
    funext j
    simp only [P5902789371170705568.f1, P5902789371170705568.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj3 : 3 ≤ j
    · have hc : Nat.choose 2 j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hc]
      constructor <;> intro h <;> omega
    · interval_cases j <;> decide
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 6 →
      Nat.count (fun j => j % 6 ≠ 4) (6 * k + N) =
        5 * k + Nat.count (fun j => j % 6 ≠ 4) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 6 * (k + 1) + N = (6 * k + N) + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm0 : (6 * k + N) % 6 = N % 6 := by omega
      have hm1 : (6 * k + N + 1) % 6 = (N + 1) % 6 := by omega
      have hm2 : (6 * k + N + 1 + 1) % 6 = (N + 1 + 1) % 6 := by omega
      have hm3 : (6 * k + N + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1) % 6 := by omega
      have hm4 : (6 * k + N + 1 + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1 + 1) % 6 := by omega
      have hm5 : (6 * k + N + 1 + 1 + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1 + 1 + 1) % 6 := by omega
      simp only [hm0, hm1, hm2, hm3, hm4, hm5]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  intro n
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  subst hn_eq
  have hnth : Nat.nth (fun j => j % 6 ≠ 4) (5 * q + r) =
      6 * q + (r + (if r = 4 then 1 else 0)) := by
    have hp_val : (fun j => j % 6 ≠ 4) (6 * q + (r + (if r = 4 then 1 else 0))) := by
      show (6 * q + (r + (if r = 4 then 1 else 0))) % 6 ≠ 4
      split_ifs <;> omega
    have hoff : Nat.count (fun j => j % 6 ≠ 4) (r + (if r = 4 then 1 else 0)) = r := by
      interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
    have hcount_val : Nat.count (fun j => j % 6 ≠ 4)
        (6 * q + (r + (if r = 4 then 1 else 0))) = 5 * q + r := by
      have hc := hcount q (r + (if r = 4 then 1 else 0)) (by split_ifs <;> omega)
      rw [hc, hoff]
    have hcountnth : Nat.nth (fun j => j % 6 ≠ 4)
        (Nat.count (fun j => j % 6 ≠ 4) (6 * q + (r + (if r = 4 then 1 else 0)))) =
        6 * q + (r + (if r = 4 then 1 else 0)) := Nat.nth_count hp_val
    rwa [hcount_val] at hcountnth
  have ha : (P5902789371170705568.a (5 * q + r) : ℤ) =
      (Nat.nth (fun j => j % 6 ≠ 4) (5 * q + r) : ℤ) := by
    simp only [P5902789371170705568.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have hfloor : ⌊(((5 * q + r : ℕ) : ℚ) + 1) / 5⌋ =
      (q : ℤ) + (if r = 4 then (1 : ℤ) else 0) := by
    rw [Int.floor_eq_iff]
    have hrQ : (r : ℚ) < 5 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hqQ : (0 : ℚ) ≤ (q : ℚ) := by positivity
    push_cast
    split_ifs with hrr
    · have hr4 : (r : ℚ) = 4 := by exact_mod_cast hrr
      constructor <;> linarith
    · have hr4 : (r : ℚ) < 4 := by
        have hlt : r < 4 := by omega
        exact_mod_cast hlt
      constructor <;> linarith
  rw [ha, hnth]
  simp only [A047256, A047256.P10615447941484584023.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  split_ifs with hrr <;> omega

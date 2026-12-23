import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, (n+1)%7+n]` -/
theorem A047362.P11680517767079436993.correct : A047362.P11680517767079436993.Spec := by
  intro n
  have hpred : (fun j => P11680517767079436993.f1 j < P11680517767079436993.f2 j) =
      (fun j => 3 ≤ (j + 1) % 7) := by
    funext j
    simp only [P11680517767079436993.f1, P11680517767079436993.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have hm : (j + 1) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hcases : (j + 1) % 7 = 0 ∨ (j + 1) % 7 = 1 ∨ (j + 1) % 7 = 2 ∨
        (j + 1) % 7 = 3 ∨ (j + 1) % 7 = 4 ∨ (j + 1) % 7 = 5 ∨
        (j + 1) % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> omega
  have ha : P11680517767079436993.a n =
      Nat.nth (fun j => 3 ≤ (j + 1) % 7) n := by
    simp only [P11680517767079436993.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 7 →
      Nat.count (fun j => 3 ≤ (j + 1) % 7) (7 * k + N) =
        4 * k + Nat.count (fun j => 3 ≤ (j + 1) % 7) N := by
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
      have hm0 : (7 * k + N + 1) % 7 = (N + 1) % 7 := by omega
      have hm1 : (7 * k + N + 1 + 1) % 7 = (N + 1 + 1) % 7 := by omega
      have hm2 : (7 * k + N + 1 + 1 + 1) % 7 = (N + 1 + 1 + 1) % 7 := by omega
      have hm3 : (7 * k + N + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1) % 7 := by omega
      have hm4 : (7 * k + N + 1 + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1 + 1) % 7 := by omega
      have hm5 : (7 * k + N + 1 + 1 + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1 + 1 + 1) % 7 := by omega
      have hm6 : (7 * k + N + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 =
          (N + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 := by omega
      simp only [hm0, hm1, hm2, hm3, hm4, hm5, hm6]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r := by
    refine ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => 3 ≤ (j + 1) % 7) (r + 2) = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => 3 ≤ (j + 1) % 7) (7 * q + (r + 2)) := by
    show 3 ≤ (7 * q + (r + 2) + 1) % 7
    omega
  have hcount_val : Nat.count (fun j => 3 ≤ (j + 1) % 7) (7 * q + (r + 2)) = n := by
    have hc := hcount q (r + 2) (by omega)
    rw [hoff_count] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => 3 ≤ (j + 1) % 7) n = 7 * q + (r + 2) := by
    have h : Nat.nth (fun j => 3 ≤ (j + 1) % 7)
        (Nat.count (fun j => 3 ≤ (j + 1) % 7) (7 * q + (r + 2))) =
        7 * q + (r + 2) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  rw [ha, hnth]
  simp only [A047362, A047362.P986576239208204357.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hfloor : ⌊(n : ℚ) / 4⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    have hnq : (n : ℚ) = 4 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
    have hr4 : (r : ℚ) < 4 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    constructor <;> push_cast <;> rw [hnq] <;> linarith
  rw [hfloor, hn_eq]
  push_cast
  ring

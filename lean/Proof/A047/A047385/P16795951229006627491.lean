import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, lcm(3, n)]+2*n+1` -/
theorem A047385.P16795951229006627491.correct : A047385.P16795951229006627491.Spec := by
  unfold P16795951229006627491.Spec
  intro n
  have hpred : (fun j => P16795951229006627491.f1 j < P16795951229006627491.f2 j) =
      (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) := by
    funext j
    simp only [P16795951229006627491.f1, P16795951229006627491.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases h3 : 3 ∣ j
    · have heq : Nat.lcm 3 j = j := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd h3 (dvd_refl j)
        · exact Nat.dvd_lcm_right 3 j
      rw [heq]
      omega
    · have hj : 0 < j := by omega
      have hg_dvd : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
      have hg_le : Nat.gcd 3 j ≤ 3 := Nat.le_of_dvd (by norm_num) hg_dvd
      have hg_ne_zero : Nat.gcd 3 j ≠ 0 := by
        intro hzero
        rw [hzero] at hg_dvd
        norm_num at hg_dvd
      have hg_cases : Nat.gcd 3 j = 1 ∨ Nat.gcd 3 j = 2 ∨ Nat.gcd 3 j = 3 := by omega
      have hg1 : Nat.gcd 3 j = 1 := by
        rcases hg_cases with h | h | h
        · exact h
        · rw [h] at hg_dvd
          norm_num at hg_dvd
        · exfalso
          apply h3
          have hdvd : Nat.gcd 3 j ∣ j := Nat.gcd_dvd_right 3 j
          rw [h] at hdvd
          exact hdvd
      have hgl : Nat.gcd 3 j * Nat.lcm 3 j = 3 * j := Nat.gcd_mul_lcm 3 j
      rw [hg1] at hgl
      omega
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 3 →
      Nat.count (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) (3 * k + N) =
        2 * k + Nat.count (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 3 * (k + 1) + N = (3 * k + N) + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm0 : (3 * k + N) % 3 = N % 3 := by omega
      have hm1 : (3 * k + N + 1) % 3 = (N + 1) % 3 := by omega
      have hm2 : (3 * k + N + 1 + 1) % 3 = (N + 1 + 1) % 3 := by omega
      simp only [hm0, hm1, hm2]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 2 ∧ n = 2 * q + r := by
    refine ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) (r + 1) = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) (3 * q + (r + 1)) := by
    show 1 ≤ (3 * q + (r + 1)) % 3 ∧ (3 * q + (r + 1)) % 3 ≤ 2
    omega
  have hcount_val : Nat.count (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2)
      (3 * q + (r + 1)) = n := by
    have hc := hcount q (r + 1) (by omega)
    rw [hoff_count] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) n =
      3 * q + (r + 1) := by
    have h : Nat.nth (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2)
        (Nat.count (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) (3 * q + (r + 1))) =
        3 * q + (r + 1) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : P16795951229006627491.a n =
      Nat.nth (fun j => 1 ≤ j % 3 ∧ j % 3 ≤ 2) n + (2 * n + 1) := by
    simp only [P16795951229006627491.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  rw [ha, hnth]
  simp only [A047385, A047385.P5979542889575210673.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hnq : (n : ℚ) = 2 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
  have hr1q : (r : ℚ) ≤ 1 := by
    have hr1 : r ≤ 1 := by omega
    exact_mod_cast hr1
  have hr0q : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  have hfloor : ⌊((n : ℚ) + 1) / 2⌋ = (q : ℤ) + (r : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> rw [hnq] <;> linarith
  rw [hfloor]
  have hnz : (n : ℤ) = 2 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
  push_cast
  rw [hnz]
  ring

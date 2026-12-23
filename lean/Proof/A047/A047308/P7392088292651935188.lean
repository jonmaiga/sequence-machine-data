import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, (n-1)*(n-1)%7]` -/
theorem A047308.P7392088292651935188.correct : A047308.P7392088292651935188.Spec := by
  unfold P7392088292651935188.Spec
  intro n
  have hpred : (fun j => (P7392088292651935188.f1 j : ℤ) < P7392088292651935188.f2 j) =
      (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) := by
    funext j
    simp only [P7392088292651935188.f1, P7392088292651935188.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj : j < 1
    · interval_cases j <;> first | decide | norm_num
    · have hj2 : 1 ≤ j := by omega
      have h1 : ((j : ℤ) - 1) = (((j - 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hj2]
        norm_num
      have htmod : Int.tmod ((j : ℤ) - 1) 7 = (((j - 1) % 7 : ℕ) : ℤ) := by
        rw [h1]
        first | rfl | simp
      have hjz : (j : ℤ) = (((j - 1 : ℕ) : ℤ)) + 1 := by
        rw [Nat.cast_sub hj2]
        push_cast
        ring
      rw [htmod, h1, hjz]
      have hm : (j % 7 ≠ 1 ∧ j % 7 ≠ 2) ↔ ((j - 1) % 7 ≠ 0 ∧ (j - 1) % 7 ≠ 1) := by
        omega
      constructor
      · intro h
        rw [hm]
        constructor
        · intro hm0
          rw [hm0] at h
          simp only [Nat.cast_zero, mul_zero] at h
          omega
        · intro hm1
          rw [hm1] at h
          simp only [Nat.cast_one, mul_one] at h
          omega
      · intro h
        rw [hm] at h
        have hmpos : 2 ≤ (j - 1) % 7 := by omega
        have htpos : 2 ≤ j - 1 := by omega
        have hcast : (2 : ℤ) ≤ (((j - 1) % 7 : ℕ) : ℤ) := by exact_mod_cast hmpos
        have htcast : (2 : ℤ) ≤ ((j - 1 : ℕ) : ℤ) := by exact_mod_cast htpos
        have hge : ((j - 1 : ℕ) : ℤ) * 2 ≤
            ((j - 1 : ℕ) : ℤ) * (((j - 1) % 7 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left hcast (by positivity)
        linarith
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 7 →
      Nat.count (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) (7 * k + N) =
        5 * k + Nat.count (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) N := by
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
      have hm : ∀ t : ℕ, (7 * k + N + t) % 7 = (N + t) % 7 := by
        intro t
        rw [show 7 * k + N + t = (N + t) + 7 * k by ring, Nat.add_mul_mod_self_left]
      have hm0 : (7 * k + N) % 7 = N % 7 := by
        have h := hm 0
        simpa using h
      simp only [hm0, hm]
      interval_cases N <;> norm_num [Nat.count_succ] <;> omega
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := by
    refine ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hs_lt : (if r < 1 then r else r + 2) < 7 := by
    split <;> omega
  have hs_ne : (if r < 1 then r else r + 2) ≠ 1 ∧ (if r < 1 then r else r + 2) ≠ 2 := by
    split <;> omega
  have hcount_s : Nat.count (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2)
      (if r < 1 then r else r + 2) = r := by
    interval_cases r <;> decide
  have hp_val : (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) (7 * q + (if r < 1 then r else r + 2)) := by
    show (7 * q + (if r < 1 then r else r + 2)) % 7 ≠ 1 ∧
      (7 * q + (if r < 1 then r else r + 2)) % 7 ≠ 2
    have hmod : ∀ s : ℕ, (7 * q + s) % 7 = s % 7 := by
      intro s
      rw [show 7 * q + s = s + 7 * q by ring, Nat.add_mul_mod_self_left]
    rw [hmod, Nat.mod_eq_of_lt hs_lt]
    exact hs_ne
  have hcount_val : Nat.count (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2)
      (7 * q + (if r < 1 then r else r + 2)) = n := by
    have hc := hcount q (if r < 1 then r else r + 2) (le_of_lt hs_lt)
    rw [hcount_s] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) n =
      7 * q + (if r < 1 then r else r + 2) := by
    have h : Nat.nth (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2)
        (Nat.count (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) (7 * q + (if r < 1 then r else r + 2))) =
        7 * q + (if r < 1 then r else r + 2) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : (P7392088292651935188.a n : ℤ) =
      (Nat.nth (fun j => j % 7 ≠ 1 ∧ j % 7 ≠ 2) n : ℤ) := by
    simp only [P7392088292651935188.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  rw [ha, hnth]
  simp only [A047308, A047308.P17500574212671478449.a,
    SequenceMachineLib.memo_apply, add_tsub_cancel_right]
  by_cases hr1 : r < 1
  · have hs : (if r < 1 then r else r + 2) = r := if_pos hr1
    have hr_eq : r = 0 := by omega
    have hrq : (r : ℚ) = 0 := by
      rw [hr_eq]
      norm_num
    have hceil : ⌈((n : ℚ)) / 5⌉ = (q : ℤ) := by
      rw [Int.ceil_eq_iff]
      have hnr : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
      have hr1q : (r : ℚ) < 1 := by exact_mod_cast hr1
      push_cast
      constructor <;> linarith
    have hnz : (n : ℤ) = 5 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
    rw [hs, hceil, hnz]
    push_cast
    ring
  · have hs : (if r < 1 then r else r + 2) = r + 2 := if_neg hr1
    have hr1' : 1 ≤ r := by omega
    have hceil : ⌈((n : ℚ)) / 5⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      have hnr : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr5q : (r : ℚ) < 5 := by exact_mod_cast hr
      have hr1q : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1'
      push_cast
      constructor <;> linarith
    have hnz : (n : ℤ) = 5 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
    rw [hs, hceil, hnz]
    push_cast
    ring

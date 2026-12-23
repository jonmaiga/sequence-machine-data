import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[0, (n-2)*(n-2)%7]` -/
theorem A047310.P5254619211767792046.correct : A047310.P5254619211767792046.Spec := by
  unfold P5254619211767792046.Spec
  intro n
  have hpred : (fun j => (P5254619211767792046.f1 j : ℤ) < P5254619211767792046.f2 j) =
      (fun j => j % 7 ≠ 2) := by
    funext j
    simp only [P5254619211767792046.f1, P5254619211767792046.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj : j < 2
    · interval_cases j <;> first | decide | norm_num
    · have hj2 : 2 ≤ j := by omega
      have h1 : ((j : ℤ) - 2) = (((j - 2 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hj2]
        norm_num
      have htmod : Int.tmod ((j : ℤ) - 2) 7 = (((j - 2) % 7 : ℕ) : ℤ) := by
        rw [h1]
        first | rfl | simp
      rw [htmod, h1]
      constructor
      · intro h
        have hm : j % 7 ≠ 2 ↔ (j - 2) % 7 ≠ 0 := by omega
        rw [hm]
        intro hm0
        rw [hm0] at h
        simp at h
      · intro h
        have hm : (j - 2) % 7 ≠ 0 := by omega
        have htpos : 0 < j - 2 := by omega
        have hmpos : 0 < (j - 2) % 7 := by omega
        have hpos : 0 < (j - 2) * ((j - 2) % 7) := Nat.mul_pos htpos hmpos
        exact_mod_cast hpos
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 7 →
      Nat.count (fun j => j % 7 ≠ 2) (7 * k + N) =
        6 * k + Nat.count (fun j => j % 7 ≠ 2) N := by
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
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 6 ∧ n = 6 * q + r := by
    refine ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hs_lt : (if r < 2 then r else r + 1) < 7 := by
    split <;> omega
  have hs_ne : (if r < 2 then r else r + 1) ≠ 2 := by
    split <;> omega
  have hcount_s : Nat.count (fun j => j % 7 ≠ 2) (if r < 2 then r else r + 1) = r := by
    interval_cases r <;> decide
  have hp_val : (fun j => j % 7 ≠ 2) (7 * q + (if r < 2 then r else r + 1)) := by
    show (7 * q + (if r < 2 then r else r + 1)) % 7 ≠ 2
    have hmod : ∀ s : ℕ, (7 * q + s) % 7 = s % 7 := by
      intro s
      rw [show 7 * q + s = s + 7 * q by ring, Nat.add_mul_mod_self_left]
    rw [hmod, Nat.mod_eq_of_lt hs_lt]
    exact hs_ne
  have hcount_val : Nat.count (fun j => j % 7 ≠ 2)
      (7 * q + (if r < 2 then r else r + 1)) = n := by
    have hc := hcount q (if r < 2 then r else r + 1) (le_of_lt hs_lt)
    rw [hcount_s] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => j % 7 ≠ 2) n =
      7 * q + (if r < 2 then r else r + 1) := by
    have h : Nat.nth (fun j => j % 7 ≠ 2)
        (Nat.count (fun j => j % 7 ≠ 2) (7 * q + (if r < 2 then r else r + 1))) =
        7 * q + (if r < 2 then r else r + 1) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : (P5254619211767792046.a n : ℤ) =
      (Nat.nth (fun j => j % 7 ≠ 2) n : ℤ) := by
    simp only [P5254619211767792046.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  rw [ha, hnth]
  simp only [A047310, A047310.P10678796183830068591.a,
    SequenceMachineLib.memo_apply, add_tsub_cancel_right]
  by_cases hr2 : r < 2
  · have hs : (if r < 2 then r else r + 1) = r := if_pos hr2
    have hfloor : ⌊(((n : ℤ) - 2 : ℚ)) / 6⌋ = (q : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      have hnr : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
      have hr2q : (r : ℚ) < 2 := by exact_mod_cast hr2
      push_cast
      constructor <;> linarith
    have hnz : (n : ℤ) = 6 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
    rw [hs, hfloor, hnz]
    push_cast
    ring
  · have hs : (if r < 2 then r else r + 1) = r + 1 := if_neg hr2
    have hr2' : 2 ≤ r := by omega
    have hfloor : ⌊(((n : ℤ) - 2 : ℚ)) / 6⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hnr : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
      have hr6q : (r : ℚ) < 6 := by exact_mod_cast hr
      have hr2q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr2'
      push_cast
      constructor <;> linarith
    have hnz : (n : ℤ) = 6 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
    rw [hs, hfloor, hnz]
    push_cast
    ring

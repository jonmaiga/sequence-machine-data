import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-n/7]` -/
theorem A047304.P267610986257530865.correct : A047304.P267610986257530865.Spec := by
  intro n
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  set m := n + (n + 6) / 6 with hm_def
  have hm_eq : m = 7 * q + r + 1 := by omega
  have hnQ : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn_eq
  have hmQ : (m : ℚ) = 7 * (q : ℚ) + (r : ℚ) + 1 := by exact_mod_cast hm_eq
  have hrQ : (r : ℚ) < 6 := by exact_mod_cast hr
  have hrQ0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  have hpm : (n : ℚ) < P267610986257530865.f1 m := by
    show (n : ℚ) < (m : ℚ) - (m : ℚ) / 7
    rw [hnQ, hmQ]
    linarith
  have hnot : ∀ j < m, ¬ (n : ℚ) < P267610986257530865.f1 j := by
    intro j hj hlt
    have hjle : j ≤ 7 * q + r := by omega
    have hjQ : (j : ℚ) ≤ 7 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hjle
    change (n : ℚ) < (j : ℚ) - (j : ℚ) / 7 at hlt
    rw [hnQ] at hlt
    linarith
  have hcount : Nat.count (fun j => (n : ℚ) < P267610986257530865.f1 j) m = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hempty : Finset.filter (fun j => (n : ℚ) < P267610986257530865.f1 j) (Finset.range m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [Finset.mem_range] at hj
      exact hnot j hj
    rw [hempty]
    simp
  have ha : P267610986257530865.a n = m := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P267610986257530865.f1 j) 0 = m
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun j => (n : ℚ) < P267610986257530865.f1 j)
        (Nat.count (fun j => (n : ℚ) < P267610986257530865.f1 j) m) = m :=
      Nat.nth_count hpm
    rw [hcount] at h
    exact h
  have hdiv : ((n : ℚ) + 6) / 6 = (q : ℚ) + 1 + (r : ℚ) / 6 := by
    rw [hnQ]
    ring
  have hfloor : ⌊(n + 6 : ℚ) / 6⌋ = (q : ℤ) + 1 := by
    rw [Int.floor_eq_iff, hdiv]
    push_cast
    constructor <;> linarith
  rw [ha]
  simp only [A047304, A047304.P14150596688592635380.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  have hmZ : (m : ℤ) = 7 * (q : ℤ) + (r : ℤ) + 1 := by exact_mod_cast hm_eq
  have hnZ : (n : ℤ) = 6 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hn_eq
  rw [hmZ, hnZ]
  ring

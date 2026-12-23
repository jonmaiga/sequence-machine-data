import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n-3)*(n-3)%7, n-1]` -/
theorem A047341.P5165183194529500855.correct : A047341.P5165183194529500855.Spec := by
  unfold P5165183194529500855.Spec
  intro n
  have hpred : (fun j => P5165183194529500855.f1 j < P5165183194529500855.f2 j) =
      (fun j => j % 7 = 3 ∨ j % 7 = 4) := by
    funext j
    simp only [P5165183194529500855.f1, P5165183194529500855.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    by_cases hj : j < 3
    · interval_cases j <;> first | decide | norm_num | rfl
    · have hj3 : 3 ≤ j := by omega
      have hx : ((j : ℤ) - 3) = (((j - 3 : ℕ)) : ℤ) := by omega
      have ht : Int.tmod ((j : ℤ) - 3) 7 = (((j - 3) % 7 : ℕ) : ℤ) := by
        rw [hx]
        first
          | rfl
          | simp
          | simp [Int.tmod]
      obtain ⟨q, r, hr, hxeq⟩ : ∃ q r : ℕ, r < 7 ∧ j - 3 = 7 * q + r :=
        ⟨(j - 3) / 7, (j - 3) % 7, Nat.mod_lt _ (by norm_num), by omega⟩
      have hmodr : (j - 3) % 7 = r := by omega
      have hj_eq : j = 7 * q + r + 3 := by omega
      have hjz : (j : ℤ) = 7 * (q : ℤ) + (r : ℤ) + 3 := by exact_mod_cast hj_eq
      have hmodj : j % 7 = (r + 3) % 7 := by omega
      rw [ht, hmodr, hjz, hmodj]
      push_cast
      interval_cases r <;> first
        | omega
        | (norm_num <;> omega)
        | (ring_nf <;> norm_num <;> omega)
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 7 →
      Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * k + N) =
        2 * k + Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) N := by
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
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 2 ∧ n = 2 * q + r := by
    refine ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (r + 3) = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + r + 3) := by
    show (7 * q + r + 3) % 7 = 3 ∨ (7 * q + r + 3) % 7 = 4
    have hmod : (7 * q + r + 3) % 7 = r + 3 := by omega
    rw [hmod]
    interval_cases r <;> norm_num
  have hcount_val : Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + r + 3) = n := by
    have hc := hcount q (r + 3) (by omega)
    rw [hoff_count] at hc
    have heq : 7 * q + r + 3 = 7 * q + (r + 3) := by ring
    rw [heq, hc]
    omega
  have hnth : Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4) n = 7 * q + r + 3 := by
    have h : Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4)
        (Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + r + 3)) =
        7 * q + r + 3 := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have ha : (P5165183194529500855.a n : ℤ) =
      (Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4) n : ℤ) := by
    simp only [P5165183194529500855.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have h0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have h1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_one]
    rw [h0]
    decide
  have h2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
    rw [h0, h1]
    decide
  have hogf : ∀ m : ℕ, SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] m =
      ((7 * (m / 2) + m % 2 + 3 : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m (fun m ih => ?_)
    by_cases hm3 : m < 3
    · interval_cases m
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    · have hm3' : 3 ≤ m := by omega
      have hd1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
      have hd2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
      have hd3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
      have hrec : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] m =
          SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (m - 1) +
          SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (m - 2) -
          SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (m - 3) := by
        have hlen1 : ([3, 1, 3] : List ℤ).length ≤ m := by
          have hlen : ([3, 1, 3] : List ℤ).length = 3 := rfl
          omega
        have hlen2 : ([1, -1, -1, 1] : List ℤ).length ≤ m + 1 := by
          have hlen : ([1, -1, -1, 1] : List ℤ).length = 4 := rfl
          omega
        have h := SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] m hlen1 hlen2
        rw [h]
        norm_num [Finset.sum_range_succ, hd1, hd2, hd3] <;> ring
      rw [hrec, ih (m - 1) (by omega), ih (m - 2) (by omega), ih (m - 3) (by omega)]
      push_cast
      omega
  have hRHS : A047341 (n + 1) = SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] n := by
    simp only [A047341, A047341.P14470691020083253190.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hdiv : n / 2 = q := by omega
  have hmodn : n % 2 = r := by omega
  rw [ha, hnth, hRHS, hogf n, hdiv, hmodn]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+1, (n+2)%7+n-3]` -/
theorem A047341.P8920986484765637686.correct : A047341.P8920986484765637686.Spec := by
  intro n
  have hpred : (fun j => (P8920986484765637686.f1 j : ℤ) < P8920986484765637686.f2 j) =
      (fun j => j % 7 = 3 ∨ j % 7 = 4) := by
    funext j
    simp only [P8920986484765637686.f1, P8920986484765637686.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
        j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
      have hlt : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcases with h | h | h | h | h | h | h <;> omega
  have ha : P8920986484765637686.a n =
      Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4) n := by
    simp only [P8920986484765637686.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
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
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 2 ∧ n = 2 * q + r := by
    refine ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (r + 3) = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + (r + 3)) := by
    show (7 * q + (r + 3)) % 7 = 3 ∨ (7 * q + (r + 3)) % 7 = 4
    omega
  have hcount_val : Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + (r + 3)) = n := by
    have hc := hcount q (r + 3) (by omega)
    rw [hoff_count] at hc
    omega
  have hnth : Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4) n = 7 * q + (r + 3) := by
    have h : Nat.nth (fun j => j % 7 = 3 ∨ j % 7 = 4)
        (Nat.count (fun j => j % 7 = 3 ∨ j % 7 = 4) (7 * q + (r + 3))) =
        7 * q + (r + 3) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  have gnum0 : ([3, 1, 3] : List ℤ).getD 0 0 = 3 := rfl
  have gnum1 : ([3, 1, 3] : List ℤ).getD 1 0 = 1 := rfl
  have gnum2 : ([3, 1, 3] : List ℤ).getD 2 0 = 3 := rfl
  have gden1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have gden2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have h0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    rw [SequenceMachineLib.ogf_zero, gnum0]
  have h1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, gnum1, gden1]
  have h2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, h0, h1, gnum2, gden1, gden2]
  have hb : ∀ m : ℕ, SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] m =
      7 * ((m / 2 : ℕ) : ℤ) + 3 + ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 3
      · interval_cases m
        · rw [h0]; norm_num
        · rw [h1]; norm_num
        · rw [h2]; norm_num
      · have hm3 : 3 ≤ m := by omega
        have hrec := SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] m (by simp; omega) (by simp; omega)
        simp [Finset.sum_range_succ] at hrec
        rw [hrec, ih (m - 1) (by omega), ih (m - 2) (by omega), ih (m - 3) (by omega)]
        omega
  have hbn := hb n
  rw [ha, hnth]
  simp only [A047341, A047341.P14470691020083253190.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hbn]
  have hdiv : n / 2 = q := by omega
  have hmod : n % 2 = r := by omega
  rw [hdiv, hmod]
  push_cast
  ring

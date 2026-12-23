import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, (n+1)%6+n]` -/
theorem A047228.P17941813876616281887.correct : A047228.P17941813876616281887.Spec := by
  intro n
  have hrec : ∀ m : ℕ, A047228.P104193079783604670.a m =
      ((6 * (m / 3) + m % 3 + 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · simp only [A047228.P104193079783604670.a]
        rw [SequenceMachineLib.rec_of_lt _ _ hm]
        interval_cases m <;> first | rfl | norm_num | decide
      · have hm4 : 4 ≤ m := by omega
        have h1 : m - 1 < m := by omega
        have h3 : m - 3 < m := by omega
        have h4 : m - 4 < m := by omega
        have ha_eq : A047228.P104193079783604670.a m =
            A047228.P104193079783604670.a (m - 1) +
              A047228.P104193079783604670.a (m - 3) -
              A047228.P104193079783604670.a (m - 4) := by
          have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hm4
          simp [h1, h3, h4] at h
          simp only [A047228.P104193079783604670.a]
          exact h
        rw [ha_eq, ih (m - 1) h1, ih (m - 3) h3, ih (m - 4) h4]
        push_cast
        omega
  have hpred : (fun j => P17941813876616281887.f1 j < P17941813876616281887.f2 j) =
      (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) := by
    funext j
    simp only [P17941813876616281887.f1, P17941813876616281887.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have hm : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hcases : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨
        j % 6 = 4 ∨ j % 6 = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> omega
  have ha : P17941813876616281887.a n =
      Nat.nth (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) n := by
    simp only [P17941813876616281887.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 6 →
      Nat.count (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) (6 * k + N) =
        3 * k + Nat.count (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) N := by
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
      have hm5 : (6 * k + N + 1 + 1 + 1 + 1 + 1) % 6 =
          (N + 1 + 1 + 1 + 1 + 1) % 6 := by omega
      simp only [hm0, hm1, hm2, hm3, hm4, hm5]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    omega
  have hoff_count : Nat.count (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) (r + 2) = r := by
    interval_cases r <;> first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ]
  have hp_val : (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) (6 * q + (r + 2)) := by
    show 2 ≤ (6 * q + (r + 2)) % 6 ∧ (6 * q + (r + 2)) % 6 < 5
    omega
  have hcount_val : Nat.count (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) (6 * q + (r + 2)) = n := by
    have hc := hcount q (r + 2) (by omega)
    rw [hoff_count] at hc
    rw [hc]
    omega
  have hnth : Nat.nth (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) n = 6 * q + (r + 2) := by
    have h : Nat.nth (fun j => 2 ≤ j % 6 ∧ j % 6 < 5)
        (Nat.count (fun j => 2 ≤ j % 6 ∧ j % 6 < 5) (6 * q + (r + 2))) =
        6 * q + (r + 2) := Nat.nth_count hp_val
    rwa [hcount_val] at h
  rw [ha, hnth]
  simp only [A047228, Nat.add_sub_cancel]
  rw [hrec n]
  have hdiv : n / 3 = q := by omega
  have hmod : n % 3 = r := by omega
  rw [hdiv, hmod]
  push_cast
  ring

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047307(n+1), A017005(n)]` -/
theorem A047305.P5515783516770256581.correct : A047305.P5515783516770256581.Spec := by
  intro n
  classical
  have hb0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    rw [SequenceMachineLib.ogf_zero]
    norm_num [List.getD]
  have hb1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0]
  have hb2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, List.getD, hb0, hb1, hb2, hb3, hb4]
  have hB : ∀ k, SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k =
      ((7 * (k / 5) + 2 + k % 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hk6 : 6 ≤ k := by omega
        have hnum : ([2, 1, 1, 1, 1, 1] : List ℤ).length ≤ k := by
          have hlen : ([2, 1, 1, 1, 1, 1] : List ℤ).length = 6 := rfl
          omega
        have hden : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 1 := by
          have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
          omega
        rw [SequenceMachineLib.ogf_eq_lags _ _ _ hnum hden]
        simp [Finset.sum_range_succ, List.getD]
        rw [ih (k - 1) (by omega), ih (k - 5) (by omega), ih (k - 6) (by omega)]
        push_cast
        omega
  have hC : ∀ k, SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k =
      ((7 * (k / 4) + 3 + k % 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · rw [SequenceMachineLib.rec_of_lt _ _ hk]
        interval_cases k <;> norm_num
      · have hk5 : 5 ≤ k := by omega
        rw [SequenceMachineLib.rec_of_le _ _ hk5]
        dsimp only
        rw [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
          if_pos (show k - 5 < k by omega), ih (k - 1) (by omega),
          ih (k - 4) (by omega), ih (k - 5) (by omega)]
        push_cast
        omega
  have hf1val : ∀ j, P5515783516770256581.f1 j =
      ((7 * (j / 4) + 3 + j % 4 : ℕ) : ℤ) := by
    intro j
    have h1 : P5515783516770256581.f1 j = A047307 (j + 1) := by
      simp only [P5515783516770256581.f1, SequenceMachineLib.memo_apply]
    have h2 : A047307 (j + 1) = SequenceMachineLib.rec ([3, 4, 5, 6, 10] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) j := by
      simp [A047307, A047307.P8705197779479072649.a]
    rw [h1, h2]
    exact hC j
  have hf2val : ∀ j, P5515783516770256581.f2 j = ((7 * j + 2 : ℕ) : ℤ) := by
    intro j
    have h1 : P5515783516770256581.f2 j = A017005 j := by
      simp only [P5515783516770256581.f2, SequenceMachineLib.memo_apply]
    have h2 : A017005 j = ((7 * j + 2 : ℕ) : ℤ) := by
      simp [A017005, A017005.P14585839201288811509.a]
    rw [h1, h2]
  have hnNth : ∀ (p : ℕ → Prop) [DecidablePred p],
      (∀ x, p x ↔ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) →
      ∀ k, Nat.nth p k = 7 * (k / 5) + 2 + k % 5 := by
    intro p inst hpchar k
    have hpB : ∀ t, p (7 * (t / 5) + 2 + t % 5) := by
      intro t
      rw [hpchar]
      omega
    have hcount : ∀ t, Nat.count p (7 * (t / 5) + 2 + t % 5) = t := by
      intro t
      induction t with
      | zero =>
        rw [show (7 * (0 / 5) + 2 + 0 % 5 : ℕ) = 2 from rfl,
          show (2 : ℕ) = (1 : ℕ) + 1 from rfl, Nat.count_succ,
          show (1 : ℕ) = (0 : ℕ) + 1 from rfl, Nat.count_succ]
        simp [hpchar]
      | succ t iht =>
        by_cases ht : t % 5 = 4
        · have e : 7 * ((t + 1) / 5) + 2 + (t + 1) % 5 =
            (7 * (t / 5) + 2 + t % 5 + 2) + 1 := by omega
          have hn1 : ¬ p (7 * (t / 5) + 2 + t % 5 + 1) := by
            rw [hpchar]
            omega
          have hn2 : ¬ p (7 * (t / 5) + 2 + t % 5 + 2) := by
            rw [hpchar]
            omega
          have hp0 := hpB t
          rw [e, Nat.count_succ,
            show 7 * (t / 5) + 2 + t % 5 + 2 = (7 * (t / 5) + 2 + t % 5 + 1) + 1 by omega,
            Nat.count_succ, Nat.count_succ, if_neg hn2, if_neg hn1, if_pos hp0, iht] <;> omega
        · have e : 7 * ((t + 1) / 5) + 2 + (t + 1) % 5 =
            (7 * (t / 5) + 2 + t % 5) + 1 := by omega
          rw [e, Nat.count_succ, if_pos (hpB t), iht] <;> omega
    have hpBk := hpB k
    have hnth : Nat.nth p (Nat.count p (7 * (k / 5) + 2 + k % 5)) =
        7 * (k / 5) + 2 + k % 5 := by
      apply Nat.nth_count <;> assumption
    rw [hcount k] at hnth
    exact hnth
  have hpcharSpec : ∀ x : ℕ,
      ((∃ j, P5515783516770256581.f1 j = (x : ℤ)) ∨
        ∃ j, P5515783516770256581.f2 j = (x : ℤ)) ↔
        (x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1val j] at hj
        have hjN : 7 * (j / 4) + 3 + j % 4 = x := by exact_mod_cast hj
        omega
      · rw [hf2val j] at hj
        have hjN : 7 * j + 2 = x := by exact_mod_cast hj
        omega
    · intro h
      rcases h with h | h | h | h | h
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2val]
        exact_mod_cast (show 7 * (x / 7) + 2 = x by omega)
      · left
        refine ⟨4 * (x / 7), ?_⟩
        rw [hf1val]
        exact_mod_cast (show 7 * ((4 * (x / 7)) / 4) + 3 + (4 * (x / 7)) % 4 = x by omega)
      · left
        refine ⟨4 * (x / 7) + 1, ?_⟩
        rw [hf1val]
        exact_mod_cast (show 7 * ((4 * (x / 7) + 1) / 4) + 3 + (4 * (x / 7) + 1) % 4 = x by omega)
      · left
        refine ⟨4 * (x / 7) + 2, ?_⟩
        rw [hf1val]
        exact_mod_cast (show 7 * ((4 * (x / 7) + 2) / 4) + 3 + (4 * (x / 7) + 2) % 4 = x by omega)
      · left
        refine ⟨4 * (x / 7) + 3, ?_⟩
        rw [hf1val]
        exact_mod_cast (show 7 * ((4 * (x / 7) + 3) / 4) + 3 + (4 * (x / 7) + 3) % 4 = x by omega)
  have htarget : A047305 (n + 1) = ((7 * (n / 5) + 2 + n % 5 : ℕ) : ℤ) := hB n
  have hnthn := hnNth (fun x => (∃ j, P5515783516770256581.f1 j = (x : ℤ)) ∨
    ∃ j, P5515783516770256581.f2 j = (x : ℤ)) hpcharSpec n
  simp only [P5515783516770256581.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnthn, htarget]

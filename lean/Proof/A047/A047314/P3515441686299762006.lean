import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047374(n+1)-2]` -/
theorem A047314.P3515441686299762006.correct : A047314.P3515441686299762006.Spec := by
  classical
  have hB0 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 0 = 4 := by
    simp [SequenceMachineLib.ogf_zero]
  have hB1 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hB0]
  have hB2 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 2 = 11 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hB0, hB1]
  have hBrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] n = SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [4, 1, 2] [1, -1, -1, 1] n hn (by show 4 ≤ n + 1; omega)
    rw [h]; simp [Finset.sum_range_succ]; ring
  have hBform : ∀ n, SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] n = ((7 * (n / 2) + 4 + n % 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [hB0, hB1, hB2]
      · have hn3 : 3 ≤ n := by omega
        rw [hBrec n hn3, ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega)]
        omega
  have hA0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hA1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hA0]
  have hA2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hA0, hA1]
  have hA3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hA0, hA1, hA2]
  have hA4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hA0, hA1, hA2, hA3]
  have hA5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hA0, hA1, hA2, hA3, hA4]
  have hArec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hn (by show 7 ≤ n + 1; omega)
    rw [h]; simp [Finset.sum_range_succ]; ring
  have hAform : ∀ n, SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = ((n + 2 * ((n + 3) / 5) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [hA0, hA1, hA2, hA3, hA4, hA5]
      · have hn6 : 6 ≤ n := by omega
        rw [hArec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        omega
  have hf1 : ∀ j, P3515441686299762006.f1 j = ((7 * (j / 2) + 2 + j % 2 : ℕ) : ℤ) := by
    intro j
    have e1 : P3515441686299762006.f1 j = A047374 (j + 1) - 2 := by
      simp [P3515441686299762006.f1]
    have e2 : A047374 (j + 1) = SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] j := by
      simp [A047374, A047374.P4917687810506494208.a]
    rw [e1, e2, hBform j]
    omega
  have hp_iff : ∀ x : ℕ, (∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx2
        apply h (2 * (x / 7))
        rw [hf1]
        omega
      · intro hx3
        apply h (2 * (x / 7) + 1)
        rw [hf1]
        omega
    · intro h j hj
      obtain ⟨h2, h3⟩ := h
      rw [hf1] at hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj2 with hj2 | hj2 <;> omega
  have hpblock : ∀ t : ℕ, (∀ j, P3515441686299762006.f1 j ≠ ((7 * t : ℕ) : ℤ)) ∧ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 1 : ℕ) : ℤ)) ∧ ¬ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 2 : ℕ) : ℤ)) ∧ ¬ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 3 : ℕ) : ℤ)) ∧ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 4 : ℕ) : ℤ)) ∧ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 5 : ℕ) : ℤ)) ∧ (∀ j, P3515441686299762006.f1 j ≠ ((7 * t + 6 : ℕ) : ℤ)) := by
    intro t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hp_iff _).2 ⟨by omega, by omega⟩
    · exact (hp_iff _).2 ⟨by omega, by omega⟩
    · intro hbad
      obtain ⟨h2, _h3⟩ := (hp_iff (7 * t + 2)).1 hbad
      omega
    · intro hbad
      obtain ⟨_h2, h3⟩ := (hp_iff (7 * t + 3)).1 hbad
      omega
    · exact (hp_iff _).2 ⟨by omega, by omega⟩
    · exact (hp_iff _).2 ⟨by omega, by omega⟩
    · exact (hp_iff _).2 ⟨by omega, by omega⟩
  have count_true : ∀ m : ℕ, (∀ j, P3515441686299762006.f1 j ≠ (m : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (m + 1) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) m + 1 := by
    intro m hm
    simp [Nat.count_succ, hm]
  have count_false : ∀ m : ℕ, ¬ (∀ j, P3515441686299762006.f1 j ≠ (m : ℤ)) → Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (m + 1) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) m := by
    intro m hm
    simp [Nat.count_succ, hm]
  have hblock : ∀ t : ℕ, Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t) = 5 * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hpblock t
      have a1 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 1) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t) + 1 := count_true _ s0
      have a2 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 2) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 1) + 1 := count_true _ s1
      have a3 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 3) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 2) := count_false _ s2
      have a4 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 4) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 3) := count_false _ s3
      have a5 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 5) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 4) + 1 := count_true _ s4
      have a6 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 6) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 5) + 1 := count_true _ s5
      have a7 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 7) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 6) + 1 := count_true _ s6
      have e : 7 * (t + 1) = 7 * t + 7 := by ring
      rw [e, a7, a6, a5, a4, a3, a2, a1, ih]; omega
  have hcounts : ∀ t : ℕ, Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 1) = 5 * t + 1 ∧ Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 2) = 5 * t + 2 ∧ Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 4) = 5 * t + 2 ∧ Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 5) = 5 * t + 3 ∧ Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 6) = 5 * t + 4 := by
    intro t
    obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := hpblock t
    have hb := hblock t
    have a1 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 1) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t) + 1 := count_true _ s0
    have a2 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 2) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 1) + 1 := count_true _ s1
    have a3 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 3) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 2) := count_false _ s2
    have a4 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 4) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 3) := count_false _ s3
    have a5 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 5) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 4) + 1 := count_true _ s4
    have a6 : Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 6) = Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (7 * t + 5) + 1 := count_true _ s5
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  intro n
  have hinf : ({x : ℕ | ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)}).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨7 * (b + 1), ?_, by omega⟩
    show ∀ j, P3515441686299762006.f1 j ≠ ((7 * (b + 1) : ℕ) : ℤ)
    exact (hp_iff _).2 ⟨by omega, by omega⟩
  have hkey : (∀ j, P3515441686299762006.f1 j ≠ ((n + 2 * ((n + 3) / 5) : ℕ) : ℤ)) ∧ Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (n + 2 * ((n + 3) / 5)) = n := by
    have hrcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hrcases with h | h | h | h | h
    · have hm_eq : n + 2 * ((n + 3) / 5) = 7 * (n / 5) := by omega
      obtain ⟨s0, _, _, _, _, _, _⟩ := hpblock (n / 5)
      constructor
      · rw [hm_eq]; exact s0
      · rw [hm_eq, hblock (n / 5)]; omega
    · have hm_eq : n + 2 * ((n + 3) / 5) = 7 * (n / 5) + 1 := by omega
      obtain ⟨_, s1, _, _, _, _, _⟩ := hpblock (n / 5)
      have hc := (hcounts (n / 5)).1
      constructor
      · rw [hm_eq]; exact s1
      · rw [hm_eq]; omega
    · have hm_eq : n + 2 * ((n + 3) / 5) = 7 * (n / 5) + 4 := by omega
      obtain ⟨_, _, _, _, s4, _, _⟩ := hpblock (n / 5)
      have hc := (hcounts (n / 5)).2.2.1
      constructor
      · rw [hm_eq]; exact s4
      · rw [hm_eq]; omega
    · have hm_eq : n + 2 * ((n + 3) / 5) = 7 * (n / 5) + 5 := by omega
      obtain ⟨_, _, _, _, _, s5, _⟩ := hpblock (n / 5)
      have hc := (hcounts (n / 5)).2.2.2.1
      constructor
      · rw [hm_eq]; exact s5
      · rw [hm_eq]; omega
    · have hm_eq : n + 2 * ((n + 3) / 5) = 7 * (n / 5) + 6 := by omega
      obtain ⟨_, _, _, _, _, _, s6⟩ := hpblock (n / 5)
      have hc := (hcounts (n / 5)).2.2.2.2
      constructor
      · rw [hm_eq]; exact s6
      · rw [hm_eq]; omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) n = n + 2 * ((n + 3) / 5) := by
    have h : Nat.nth (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (Nat.count (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) (n + 2 * ((n + 3) / 5))) = n + 2 * ((n + 3) / 5) := Nat.nth_count hkey.1
    rwa [hkey.2] at h
  have ha_eq : P3515441686299762006.a n = n + 2 * ((n + 3) / 5) := by
    have h : P3515441686299762006.a n = Nat.nth (fun x : ℕ => ∀ j, P3515441686299762006.f1 j ≠ (x : ℤ)) n := by
      simp [P3515441686299762006.a, SequenceMachineLib.nth_eq]
    rw [h]; exact hnth
  have hA_eq : A047314 (n + 1) = ((n + 2 * ((n + 3) / 5) : ℕ) : ℤ) := by
    have h := hAform n
    simpa [A047314, A047314.P876396491960630630.a] using h
  rw [ha_eq, hA_eq]

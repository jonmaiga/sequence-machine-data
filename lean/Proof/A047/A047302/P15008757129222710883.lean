import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[∑[((n+2)²-1)%4+1]]+1]` -/
theorem A047302.P15008757129222710883.correct : A047302.P15008757129222710883.Spec := by
  classical
  have htmod_nat : ∀ x : ℕ, Int.tmod (x : ℤ) (4 : ℤ) = ((x % 4 : ℕ) : ℤ) := by
    intro x
    first
      | rfl
      | simp [Int.tmod]
  have hcast : ∀ j : ℕ, (((j : ℤ) + 2) ^ 2 - 1) = ((((j + 2) ^ 2 - 1 : ℕ)) : ℤ) := by
    intro j
    have hpos : 1 ≤ (j + 2) ^ 2 := by
      have h : 0 < (j + 2) ^ 2 := by positivity
      omega
    simp [Nat.cast_sub hpos]
  have hf3_nat : ∀ j : ℕ, P15008757129222710883.f3 j =
      ((((j + 2) ^ 2 - 1) % 4 : ℕ) : ℤ) + 1 := by
    intro j
    simp only [P15008757129222710883.f3, SequenceMachineLib.memo_apply]
    rw [hcast j, htmod_nat]
  have hf3_per2 : ∀ j : ℕ, P15008757129222710883.f3 (j + 2) =
      P15008757129222710883.f3 j := by
    intro j
    rw [hf3_nat (j + 2), hf3_nat j]
    have hsq : (j + 2 + 2) ^ 2 = (j + 2) ^ 2 + 4 * (j + 3) := by ring
    have hpos : 1 ≤ (j + 2) ^ 2 := by
      have h : 0 < (j + 2) ^ 2 := by positivity
      omega
    have heq : (j + 2 + 2) ^ 2 - 1 = ((j + 2) ^ 2 - 1) + 4 * (j + 3) := by omega
    rw [heq]
    have hmod : (((j + 2) ^ 2 - 1) + 4 * (j + 3)) % 4 = ((j + 2) ^ 2 - 1) % 4 := by omega
    rw [hmod]
  have hf30 : P15008757129222710883.f3 0 = 4 := by
    simp only [P15008757129222710883.f3, SequenceMachineLib.memo_apply]
    decide
  have hf31 : P15008757129222710883.f3 1 = 1 := by
    simp only [P15008757129222710883.f3, SequenceMachineLib.memo_apply]
    decide
  have hf3_formula : ∀ j : ℕ, P15008757129222710883.f3 j =
      if j % 2 = 0 then 4 else 1 := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j IH
    by_cases hj : j < 2
    · have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [hf30]
      · simp [hf31]
    · have hper := hf3_per2 (j - 2)
      have e : j - 2 + 2 = j := by omega
      rw [e] at hper
      rw [hper, IH (j - 2) (by omega)]
      have hmod : (j - 2) % 2 = j % 2 := by omega
      rw [hmod]
  have hf3_even : ∀ k : ℕ, P15008757129222710883.f3 (2 * k) = 4 := by
    intro k
    rw [hf3_formula (2 * k)]
    have h : (2 * k) % 2 = 0 := by omega
    rw [if_pos h]
  have hf3_odd : ∀ k : ℕ, P15008757129222710883.f3 (2 * k + 1) = 1 := by
    intro k
    rw [hf3_formula (2 * k + 1)]
    have h : ¬ ((2 * k + 1) % 2 = 0) := by omega
    rw [if_neg h]
  have hf2_succ : ∀ n : ℕ, P15008757129222710883.f2 (n + 1) =
      P15008757129222710883.f2 n + P15008757129222710883.f3 (n + 1) := by
    intro n
    simp only [P15008757129222710883.f2, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf2_even : ∀ k : ℕ, P15008757129222710883.f2 (2 * k) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero => simp [P15008757129222710883.f2, hf30]
    | succ k IH =>
      have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [e1, hf2_succ (2 * k + 1), hf2_succ (2 * k), IH, hf3_odd k]
      have e3 : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
      rw [e3, hf3_even (k + 1)]
      push_cast
      ring
  have hf2_odd : ∀ k : ℕ, P15008757129222710883.f2 (2 * k + 1) = 5 * (k : ℤ) + 5 := by
    intro k
    rw [hf2_succ (2 * k), hf2_even k, hf3_odd k]
    ring
  have hex_iff : ∀ m : ℕ, (∃ j, P15008757129222710883.f2 j = (m : ℤ)) ↔
      (4 ≤ m ∧ (m % 5 = 0 ∨ m % 5 = 4)) := by
    intro m
    constructor
    · rintro ⟨j, hj⟩
      have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hpar with hjpar | hjpar
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
        subst hk
        rw [hf2_even k] at hj
        have hm_eq : m = 5 * k + 4 := by omega
        subst hm_eq
        exact ⟨by omega, Or.inr (by omega)⟩
      · obtain ⟨k, hk⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
        subst hk
        rw [hf2_odd k] at hj
        have hm_eq : m = 5 * k + 5 := by omega
        subst hm_eq
        exact ⟨by omega, Or.inl (by omega)⟩
    · rintro ⟨hm4, hmmod⟩
      rcases hmmod with h | h
      · obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 5 := ⟨(m - 5) / 5, by omega⟩
        refine ⟨2 * k + 1, ?_⟩
        rw [hf2_odd k]
        omega
      · obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 4 := ⟨m / 5, by omega⟩
        refine ⟨2 * k, ?_⟩
        rw [hf2_even k]
        omega
  have hf1_ge1 : ∀ m : ℕ, 1 ≤ m → P15008757129222710883.f1 m =
      if (m % 5 = 0 ∨ m % 5 = 4) then 2 else 1 := by
    intro m hm
    simp only [P15008757129222710883.f1, SequenceMachineLib.memo_apply]
    by_cases hcond : (m % 5 = 0 ∨ m % 5 = 4)
    · have hm4 : 4 ≤ m := by
        rcases hcond with h | h <;> omega
      have hex : ∃ j, P15008757129222710883.f2 j = (m : ℤ) :=
        (hex_iff m).mpr ⟨hm4, hcond⟩
      rw [if_pos hex, if_pos hcond]
    · have hnex : ¬ ∃ j, P15008757129222710883.f2 j = (m : ℤ) := by
        intro hex
        exact hcond ((hex_iff m).mp hex).2
      rw [if_neg hnex, if_neg hcond]
  have hf10 : P15008757129222710883.f1 0 = 1 := by
    simp only [P15008757129222710883.f1, SequenceMachineLib.memo_apply]
    have hnex : ¬ ∃ j, P15008757129222710883.f2 j = ((0 : ℕ) : ℤ) := by
      intro hex
      have h4 := ((hex_iff 0).mp hex).1
      omega
    rw [if_neg hnex]
  have hf11 : P15008757129222710883.f1 1 = 1 := by
    rw [hf1_ge1 1 (by norm_num)]
    decide
  have hf12 : P15008757129222710883.f1 2 = 1 := by
    rw [hf1_ge1 2 (by norm_num)]
    decide
  have hf13 : P15008757129222710883.f1 3 = 1 := by
    rw [hf1_ge1 3 (by norm_num)]
    decide
  have hf14 : P15008757129222710883.f1 4 = 2 := by
    rw [hf1_ge1 4 (by norm_num)]
    decide
  have hf15 : P15008757129222710883.f1 5 = 2 := by
    rw [hf1_ge1 5 (by norm_num)]
    decide
  have ha_step : ∀ k : ℕ, P15008757129222710883.a (k + 1) =
      P15008757129222710883.a k + P15008757129222710883.f1 (k + 1) := by
    intro k
    simp only [P15008757129222710883.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P15008757129222710883.a 0 = 1 := by
    simp [P15008757129222710883.a, hf10]
  have ha1 : P15008757129222710883.a 1 = 2 := by
    simpa [hf11, ha0] using ha_step 0
  have ha2 : P15008757129222710883.a 2 = 3 := by
    simpa [hf12, ha1] using ha_step 1
  have ha3 : P15008757129222710883.a 3 = 4 := by
    simpa [hf13, ha2] using ha_step 2
  have ha4 : P15008757129222710883.a 4 = 6 := by
    simpa [hf14, ha3] using ha_step 3
  have ha5 : P15008757129222710883.a 5 = 8 := by
    simpa [hf15, ha4] using ha_step 4
  have hf1_period : ∀ n : ℕ, 6 ≤ n →
      P15008757129222710883.f1 n = P15008757129222710883.f1 (n - 5) := by
    intro n hn
    rw [hf1_ge1 n (by omega), hf1_ge1 (n - 5) (by omega)]
    have hmod : n % 5 = (n - 5) % 5 := by omega
    rw [hmod]
  have ha_step_int : ∀ k : ℕ, ((P15008757129222710883.a (k + 1) : ℕ) : ℤ) =
      (P15008757129222710883.a k : ℤ) + (P15008757129222710883.f1 (k + 1) : ℤ) := by
    intro k
    exact_mod_cast ha_step k
  have ha_rec : ∀ n : ℕ, 6 ≤ n → (P15008757129222710883.a n : ℤ) =
      (P15008757129222710883.a (n - 1) : ℤ) + (P15008757129222710883.a (n - 5) : ℤ) -
        (P15008757129222710883.a (n - 6) : ℤ) := by
    intro n hn
    have h1 := ha_step_int (n - 1)
    have e1 : n - 1 + 1 = n := by omega
    rw [e1] at h1
    have h2 := ha_step_int (n - 6)
    have e2 : n - 6 + 1 = n - 5 := by omega
    rw [e2] at h2
    have hp := hf1_period n hn
    have hpz : ((P15008757129222710883.f1 n : ℕ) : ℤ) =
        ((P15008757129222710883.f1 (n - 5) : ℕ) : ℤ) := by rw [hp]
    omega
  have hRHS : ∀ n : ℕ, A047302 (n + 1) =
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047302, A047302.P12476542973897248559.a]
  have hb_rec : ∀ n : ℕ, 6 ≤ n →
      SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
          SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
            SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] n
      (by show 6 ≤ n; exact hn) (by show 7 ≤ n + 1; omega)
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hb0 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 1 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [1, 1, 1, 1, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  intro n
  rw [hRHS n]
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 6
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
  · have hn6 : 6 ≤ n := by omega
    have hI1 := IH (n - 1) (by omega)
    have hI5 := IH (n - 5) (by omega)
    have hI6 := IH (n - 6) (by omega)
    rw [ha_rec n hn6, hb_rec n hn6, hI1, hI5, hI6]

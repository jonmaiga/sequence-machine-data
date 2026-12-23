import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[A047330(n+1)]+2]` -/
theorem A047373.P17215818277224627350.correct : A047373.P17215818277224627350.Spec := by
  classical
  have dg1 : List.getD [1, -1, 0, 0, 0, -1, 1] 1 (0 : ℤ) = (-1 : ℤ) := by decide
  have dg2 : List.getD [1, -1, 0, 0, 0, -1, 1] 2 (0 : ℤ) = (0 : ℤ) := by decide
  have dg3 : List.getD [1, -1, 0, 0, 0, -1, 1] 3 (0 : ℤ) = (0 : ℤ) := by decide
  have dg4 : List.getD [1, -1, 0, 0, 0, -1, 1] 4 (0 : ℤ) = (0 : ℤ) := by decide
  have dg5 : List.getD [1, -1, 0, 0, 0, -1, 1] 5 (0 : ℤ) = (-1 : ℤ) := by decide
  have dg6 : List.getD [1, -1, 0, 0, 0, -1, 1] 6 (0 : ℤ) = (1 : ℤ) := by decide
  have nd0 : List.getD [0, 1, 2, 2, 1, 1] 0 (0 : ℤ) = (0 : ℤ) := by decide
  have nd1 : List.getD [0, 1, 2, 2, 1, 1] 1 (0 : ℤ) = (1 : ℤ) := by decide
  have nd2 : List.getD [0, 1, 2, 2, 1, 1] 2 (0 : ℤ) = (2 : ℤ) := by decide
  have nd3 : List.getD [0, 1, 2, 2, 1, 1] 3 (0 : ℤ) = (2 : ℤ) := by decide
  have nd4 : List.getD [0, 1, 2, 2, 1, 1] 4 (0 : ℤ) = (1 : ℤ) := by decide
  have nd5 : List.getD [0, 1, 2, 2, 1, 1] 5 (0 : ℤ) = (1 : ℤ) := by decide
  have e0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, nd0]
  have e1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, e0, nd1, dg1]
  have e2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, e0, e1, nd2, dg1, dg2]
  have e3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, e0, e1, e2, nd3, dg1, dg2, dg3]
  have e4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, e0, e1, e2, e3, nd4, dg1, dg2, dg3, dg4]
  have e5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, nd5, dg1, dg2, dg3, dg4, dg5]
  have hBval : ∀ k : ℕ, A047330.P14598785486968771483.a k = SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp [A047330.P14598785486968771483.a]
  have hb0 : A047330.P14598785486968771483.a 0 = 0 := by rw [hBval 0]; exact e0
  have hb1 : A047330.P14598785486968771483.a 1 = 1 := by rw [hBval 1]; exact e1
  have hb2 : A047330.P14598785486968771483.a 2 = 3 := by rw [hBval 2]; exact e2
  have hb3 : A047330.P14598785486968771483.a 3 = 5 := by rw [hBval 3]; exact e3
  have hb4 : A047330.P14598785486968771483.a 4 = 6 := by rw [hBval 4]; exact e4
  have hb5 : A047330.P14598785486968771483.a 5 = 7 := by rw [hBval 5]; exact e5
  have hBrec : ∀ n : ℕ, 6 ≤ n → A047330.P14598785486968771483.a n = A047330.P14598785486968771483.a (n - 1) + A047330.P14598785486968771483.a (n - 5) - A047330.P14598785486968771483.a (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; exact hn) (by show 7 ≤ n + 1; omega)
    rw [hBval n, hBval (n - 1), hBval (n - 5), hBval (n - 6), h]
    simp [Finset.sum_range_succ, dg1, dg2, dg3, dg4, dg5, dg6] <;> ring
  have hBstep : ∀ n : ℕ, A047330.P14598785486968771483.a (n + 5) = A047330.P14598785486968771483.a n + 7 := by
    intro n
    induction n with
    | zero => simp [hb5, hb0]
    | succ n ih =>
      have hrec : A047330.P14598785486968771483.a (n + 6) = A047330.P14598785486968771483.a (n + 5) + A047330.P14598785486968771483.a (n + 1) - A047330.P14598785486968771483.a n := by
        have h := hBrec (n + 6) (by omega)
        simpa using h
      show A047330.P14598785486968771483.a (n + 6) = A047330.P14598785486968771483.a (n + 1) + 7
      rw [hrec, ih]
      ring
  have iterB : ∀ k r : ℕ, A047330.P14598785486968771483.a (5 * k + r) = A047330.P14598785486968771483.a r + 7 * (k : ℤ) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have heq : 5 * (k + 1) + r = (5 * k + r) + 5 := by ring
      rw [heq, hBstep, ih r]
      push_cast
      ring
  have hBform : ∀ j : ℕ, A047330.P14598785486968771483.a j = A047330.P14598785486968771483.a (j % 5) + 7 * ((j / 5 : ℕ) : ℤ) := by
    intro j
    have hj : j = 5 * (j / 5) + j % 5 := by omega
    conv_lhs => rw [hj]
    exact iterB (j / 5) (j % 5)
  have hf2 : ∀ j : ℕ, P17215818277224627350.f2 j = (A047330.P14598785486968771483.a j : ℤ) := by
    intro j
    simp [P17215818277224627350.f2, A047330]
  have hp2 : ∀ x : ℕ, (∀ j, P17215818277224627350.f2 j ≠ (x : ℤ)) ↔ x % 7 = 2 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro h
      by_contra hx
      push Not at hx
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt : x % 7 < 7 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hcases with h7 | h7 | h7 | h7 | h7
      · refine h (5 * (x / 7)) ?_
        rw [hf2, hBform]
        have hd : (5 * (x / 7)) / 5 = x / 7 := by omega
        have hm : (5 * (x / 7)) % 5 = 0 := by omega
        rw [hd, hm, hb0]
        have hxeq : x = 7 * (x / 7) := by omega
        omega
      · refine h (5 * (x / 7) + 1) ?_
        rw [hf2, hBform]
        have hd : (5 * (x / 7) + 1) / 5 = x / 7 := by omega
        have hm : (5 * (x / 7) + 1) % 5 = 1 := by omega
        rw [hd, hm, hb1]
        have hxeq : x = 7 * (x / 7) + 1 := by omega
        omega
      · refine h (5 * (x / 7) + 2) ?_
        rw [hf2, hBform]
        have hd : (5 * (x / 7) + 2) / 5 = x / 7 := by omega
        have hm : (5 * (x / 7) + 2) % 5 = 2 := by omega
        rw [hd, hm, hb2]
        have hxeq : x = 7 * (x / 7) + 3 := by omega
        omega
      · refine h (5 * (x / 7) + 3) ?_
        rw [hf2, hBform]
        have hd : (5 * (x / 7) + 3) / 5 = x / 7 := by omega
        have hm : (5 * (x / 7) + 3) % 5 = 3 := by omega
        rw [hd, hm, hb3]
        have hxeq : x = 7 * (x / 7) + 5 := by omega
        omega
      · refine h (5 * (x / 7) + 4) ?_
        rw [hf2, hBform]
        have hd : (5 * (x / 7) + 4) / 5 = x / 7 := by omega
        have hm : (5 * (x / 7) + 4) % 5 = 4 := by omega
        rw [hd, hm, hb4]
        have hxeq : x = 7 * (x / 7) + 6 := by omega
        omega
    · intro hx j heq
      rw [hf2] at heq
      have hBj := hBform j
      have hj5 : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
        have hlt : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hj5 with hj | hj | hj | hj | hj <;> simp only [hj, hb0, hb1, hb2, hb3, hb4] at hBj <;> omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17215818277224627350.f2 j ≠ (x : ℤ)) m = 2 * (m / 7) + (if 3 ≤ m % 7 then 1 else 0) + (if 5 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17215818277224627350.f2 j ≠ (m : ℤ)
      · have hmod : m % 7 = 2 ∨ m % 7 = 4 := (hp2 m).mp hm
        rw [if_pos hm]
        split_ifs <;> omega
      · have hmod : m % 7 ≠ 2 ∧ m % 7 ≠ 4 := by
          constructor
          · intro h7; exact hm ((hp2 m).mpr (Or.inl h7))
          · intro h7; exact hm ((hp2 m).mpr (Or.inr h7))
        rw [if_neg hm]
        split_ifs <;> omega
  have hn2 : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17215818277224627350.f2 j ≠ (x : ℤ)) n = 7 * (n / 2) + 2 + 2 * (n % 2) := by
    intro n
    have hpc : ∀ j, P17215818277224627350.f2 j ≠ ((7 * (n / 2) + 2 + 2 * (n % 2) : ℕ) : ℤ) := by
      apply (hp2 _).mpr
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
      · left; rw [h]; omega
      · right; rw [h]; omega
    have hcdiv : (7 * (n / 2) + 2 + 2 * (n % 2)) / 7 = n / 2 := by omega
    have hcmod : (7 * (n / 2) + 2 + 2 * (n % 2)) % 7 = 2 + 2 * (n % 2) := by omega
    have hcountc : Nat.count (fun x => ∀ j, P17215818277224627350.f2 j ≠ (x : ℤ)) (7 * (n / 2) + 2 + 2 * (n % 2)) = n := by
      rw [hcount2, hcdiv, hcmod]
      have hn2eq : n = 2 * (n / 2) + n % 2 := by omega
      have hr : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      split_ifs <;> omega
    have hnth := Nat.nth_count (p := fun x => ∀ j, P17215818277224627350.f2 j ≠ (x : ℤ)) hpc
    rw [hcountc] at hnth
    exact hnth
  have hf1 : ∀ n : ℕ, P17215818277224627350.f1 n = 7 * (n / 2) + 2 + 2 * (n % 2) + 2 := by
    intro n
    simp only [P17215818277224627350.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn2 n]
  have hp1 : ∀ x : ℕ, (∀ j, P17215818277224627350.f1 j ≠ x) ↔ x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx7
        refine h (2 * (x / 7)) ?_
        rw [hf1]
        have hd : (2 * (x / 7)) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7)) % 2 = 0 := by omega
        rw [hd, hm]
        omega
      · intro hx7
        refine h (2 * (x / 7) + 1) ?_
        rw [hf1]
        have hd : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7) + 1) % 2 = 1 := by omega
        rw [hd, hm]
        omega
    · intro hx j heq
      rw [hf1] at heq
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
      · rw [hj] at heq; exact hx.1 (by omega)
      · rw [hj] at heq; exact hx.2 (by omega)
  have hcount1 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17215818277224627350.f1 j ≠ x) m = m - 2 * (m / 7) - (if 5 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17215818277224627350.f1 j ≠ m
      · have hmod : m % 7 ≠ 4 ∧ m % 7 ≠ 6 := (hp1 m).mp hm
        rw [if_pos hm]
        split_ifs <;> omega
      · have hmod : m % 7 = 4 ∨ m % 7 = 6 := by
          by_cases h4 : m % 7 = 4
          · exact Or.inl h4
          · right
            by_contra h6
            exact hm ((hp1 m).mpr ⟨h4, h6⟩)
        rw [if_neg hm]
        split_ifs <;> omega
  have ht0 : P12421009453321775014.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 0 (by decide)
    simpa [P12421009453321775014.a] using h
  have ht1 : P12421009453321775014.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 1 (by decide)
    simpa [P12421009453321775014.a] using h
  have ht2 : P12421009453321775014.a 2 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 2 (by decide)
    simpa [P12421009453321775014.a] using h
  have ht3 : P12421009453321775014.a 3 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 3 (by decide)
    simpa [P12421009453321775014.a] using h
  have ht4 : P12421009453321775014.a 4 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) 4 (by decide)
    simpa [P12421009453321775014.a] using h
  have hTstep : ∀ n : ℕ, P12421009453321775014.a (n + 5) = P12421009453321775014.a n + 7 := by
    intro n
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n + 5) (by show 5 ≤ n + 5; omega)
    show SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) (n + 5) = SequenceMachineLib.rec [0, 1, 2, 3, 5] (fun n a => a (n - 5) + 7) n + 7
    rw [h]
    have hlt : n < n + 5 := by omega
    simp [hlt]
  have iterT : ∀ k r : ℕ, P12421009453321775014.a (5 * k + r) = P12421009453321775014.a r + 7 * k := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have heq : 5 * (k + 1) + r = (5 * k + r) + 5 := by ring
      rw [heq, hTstep, ih r]
      ring
  have hTform : ∀ n : ℕ, P12421009453321775014.a n = P12421009453321775014.a (n % 5) + 7 * (n / 5) := by
    intro n
    have hn : n = 5 * (n / 5) + n % 5 := by omega
    conv_lhs => rw [hn]
    exact iterT (n / 5) (n % 5)
  have keyT : ∀ r : ℕ, r < 5 → P12421009453321775014.a r ≠ 4 ∧ P12421009453321775014.a r ≠ 6 ∧ P12421009453321775014.a r < 7 ∧ P12421009453321775014.a r - (if 5 ≤ P12421009453321775014.a r then 1 else 0) = r := by
    intro r hr
    interval_cases r <;> norm_num [ht0, ht1, ht2, ht3, ht4]
  have hn1 : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17215818277224627350.f1 j ≠ x) n = P12421009453321775014.a n := by
    intro n
    have hk := keyT (n % 5) (Nat.mod_lt _ (by norm_num))
    obtain ⟨hne4, hne6, hlt7, hred⟩ := hk
    have hTn := hTform n
    have hmod7 : P12421009453321775014.a n % 7 = P12421009453321775014.a (n % 5) := by omega
    have hdiv7 : P12421009453321775014.a n / 7 = n / 5 := by omega
    have hpTn : ∀ j, P17215818277224627350.f1 j ≠ P12421009453321775014.a n := by
      apply (hp1 _).mpr
      constructor <;> omega
    have hcountTn : Nat.count (fun x => ∀ j, P17215818277224627350.f1 j ≠ x) (P12421009453321775014.a n) = n := by
      rw [hcount1, hdiv7, hmod7]
      have hn_eq : n = 5 * (n / 5) + n % 5 := by omega
      split_ifs with hif
      · rw [if_pos hif] at hred; omega
      · rw [if_neg hif] at hred; omega
    have hnth := Nat.nth_count (p := fun x => ∀ j, P17215818277224627350.f1 j ≠ x) hpTn
    rw [hcountTn] at hnth
    exact hnth
  intro n
  have ha : (P17215818277224627350.a n : ℤ) = (P12421009453321775014.a n : ℤ) := by
    simp only [P17215818277224627350.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn1 n]
  have hRHS : A047373 (n + 1) = (P12421009453321775014.a n : ℤ) := by
    simp [A047373]
  rw [ha, hRHS]

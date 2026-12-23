import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-(2*n)²%7]` -/
theorem A047343.P11443610120869613213.correct : A047343.P11443610120869613213.Spec := by
  intro n
  have hf_block : ∀ q t : ℕ, t < 7 →
      P11443610120869613213.f1 (7 * q + t) =
        (7 * (q : ℤ) + (t : ℤ) + 1) - (((2 * t) ^ 2 % 7 : ℕ) : ℤ) := by
    intro q t ht
    have hmod : (2 * (7 * q + t)) ^ 2 % 7 = (2 * t) ^ 2 % 7 := by
      have he : (2 * (7 * q + t)) ^ 2 =
          (2 * t) ^ 2 + 7 * (28 * q ^ 2 + 8 * q * t) := by ring
      rw [he]
      exact Nat.add_mul_mod_self_left _ _ _
    simp only [P11443610120869613213.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
    push_cast
    ring
  have hf0 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q) = 7 * (q : ℤ) + 1 := by
    intro q
    have h := hf_block q 0 (by norm_num)
    simpa using h
  have hf1 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 1) = 7 * (q : ℤ) - 2 := by
    intro q
    rw [hf_block q 1 (by norm_num)]
    norm_num <;> ring
  have hf2 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 2) = 7 * (q : ℤ) + 1 := by
    intro q
    rw [hf_block q 2 (by norm_num)]
    norm_num <;> ring
  have hf3 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 3) = 7 * (q : ℤ) + 3 := by
    intro q
    rw [hf_block q 3 (by norm_num)]
    norm_num <;> ring
  have hf4 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 4) = 7 * (q : ℤ) + 4 := by
    intro q
    rw [hf_block q 4 (by norm_num)]
    norm_num <;> ring
  have hf5 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 5) = 7 * (q : ℤ) + 4 := by
    intro q
    rw [hf_block q 5 (by norm_num)]
    norm_num <;> ring
  have hf6 : ∀ q : ℕ, P11443610120869613213.f1 (7 * q + 6) = 7 * (q : ℤ) + 3 := by
    intro q
    rw [hf_block q 6 (by norm_num)]
    norm_num <;> ring
  have hf_le : ∀ m : ℕ, P11443610120869613213.f1 m ≤ (m : ℤ) + 1 := by
    intro m
    simp only [P11443610120869613213.f1, SequenceMachineLib.memo_apply]
    have hnonneg : (0 : ℤ) ≤ (((2 * m) ^ 2 % 7 : ℕ) : ℤ) := by positivity
    linarith
  have hP : ∀ j : ℕ,
      (∀ l < j, P11443610120869613213.f1 l < P11443610120869613213.f1 j) ↔
        (j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨q, t, ht, hj⟩ :
        ∃ q t : ℕ, t < 7 ∧ j = 7 * q + t :=
      ⟨j / 7, j % 7, Nat.mod_lt j (by norm_num), (Nat.div_add_mod j 7).symm⟩
    subst hj
    have hmod : (7 * q + t) % 7 = t := by omega
    rw [hmod]
    interval_cases t
    · constructor
      · intro _
        exact Or.inl rfl
      · intro _ l hl
        simp only [add_zero] at hl ⊢
        rw [hf0 q]
        have hle := hf_le l
        have hltz : (l : ℤ) < 7 * (q : ℤ) := by exact_mod_cast hl
        omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * q) (by omega)
        rw [hf0 q, hf1 q] at hlt
        omega
      · intro hdis
        norm_num at hdis
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * q) (by omega)
        rw [hf0 q, hf2 q] at hlt
        omega
      · intro hdis
        norm_num at hdis
    · constructor
      · intro _
        exact Or.inr (Or.inl rfl)
      · intro _ l hl
        rw [hf3 q]
        by_cases hlq : l < 7 * q
        · have hle := hf_le l
          have hltz : (l : ℤ) < 7 * (q : ℤ) := by exact_mod_cast hlq
          omega
        · have hcases : l = 7 * q ∨ l = 7 * q + 1 ∨ l = 7 * q + 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · rw [hf0 q]
            omega
          · rw [hf1 q]
            omega
          · rw [hf2 q]
            omega
    · constructor
      · intro _
        exact Or.inr (Or.inr rfl)
      · intro _ l hl
        rw [hf4 q]
        by_cases hlq : l < 7 * q
        · have hle := hf_le l
          have hltz : (l : ℤ) < 7 * (q : ℤ) := by exact_mod_cast hlq
          omega
        · have hcases :
              l = 7 * q ∨ l = 7 * q + 1 ∨ l = 7 * q + 2 ∨ l = 7 * q + 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [hf0 q]
            omega
          · rw [hf1 q]
            omega
          · rw [hf2 q]
            omega
          · rw [hf3 q]
            omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * q + 4) (by omega)
        rw [hf4 q, hf5 q] at hlt
        omega
      · intro hdis
        norm_num at hdis
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (7 * q + 4) (by omega)
        rw [hf4 q, hf6 q] at hlt
        omega
      · intro hdis
        norm_num at hdis
  have hQt0 : ∀ q : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) := by
    intro q
    show (7 * q) % 7 = 0 ∨ (7 * q) % 7 = 3 ∨ (7 * q) % 7 = 4
    left
    omega
  have hQf1 : ∀ q : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 1) := by
    intro q
    show ¬ ((7 * q + 1) % 7 = 0 ∨ (7 * q + 1) % 7 = 3 ∨ (7 * q + 1) % 7 = 4)
    have hm : (7 * q + 1) % 7 = 1 := by omega
    rw [hm]
    norm_num
  have hQf2 : ∀ q : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 2) := by
    intro q
    show ¬ ((7 * q + 2) % 7 = 0 ∨ (7 * q + 2) % 7 = 3 ∨ (7 * q + 2) % 7 = 4)
    have hm : (7 * q + 2) % 7 = 2 := by omega
    rw [hm]
    norm_num
  have hQt3 : ∀ q : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) := by
    intro q
    show (7 * q + 3) % 7 = 0 ∨ (7 * q + 3) % 7 = 3 ∨ (7 * q + 3) % 7 = 4
    right
    left
    omega
  have hQt4 : ∀ q : ℕ, (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) := by
    intro q
    show (7 * q + 4) % 7 = 0 ∨ (7 * q + 4) % 7 = 3 ∨ (7 * q + 4) % 7 = 4
    right
    right
    omega
  have hQf5 : ∀ q : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 5) := by
    intro q
    show ¬ ((7 * q + 5) % 7 = 0 ∨ (7 * q + 5) % 7 = 3 ∨ (7 * q + 5) % 7 = 4)
    have hm : (7 * q + 5) % 7 = 5 := by omega
    rw [hm]
    norm_num
  have hQf6 : ∀ q : ℕ, ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 6) := by
    intro q
    show ¬ ((7 * q + 6) % 7 = 0 ∨ (7 * q + 6) % 7 = 3 ∨ (7 * q + 6) % 7 = 4)
    have hm : (7 * q + 6) % 7 = 6 := by omega
    rw [hm]
    norm_num
  have hcount_step3 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) =
        Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) + 1 := by
    intro q
    have e3 : 7 * q + 3 = (7 * q + 2) + 1 := by ring
    have e2 : 7 * q + 2 = (7 * q + 1) + 1 := by ring
    have e1 : 7 * q + 1 = (7 * q) + 1 := by ring
    rw [e3, e2, e1]
    simp only [Nat.count_succ]
    simp [hQt0 q, hQf1 q, hQf2 q] <;> omega
  have hcount_step4 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) =
        Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) + 2 := by
    intro q
    have e4 : 7 * q + 4 = (7 * q + 3) + 1 := by ring
    have e3 : 7 * q + 3 = (7 * q + 2) + 1 := by ring
    have e2 : 7 * q + 2 = (7 * q + 1) + 1 := by ring
    have e1 : 7 * q + 1 = (7 * q) + 1 := by ring
    rw [e4, e3, e2, e1]
    simp only [Nat.count_succ]
    simp [hQt0 q, hQf1 q, hQf2 q, hQt3 q] <;> omega
  have hcount_step7 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 7) =
        Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) + 3 := by
    intro q
    have e7 : 7 * q + 7 = (7 * q + 6) + 1 := by ring
    have e6 : 7 * q + 6 = (7 * q + 5) + 1 := by ring
    have e5 : 7 * q + 5 = (7 * q + 4) + 1 := by ring
    have e4 : 7 * q + 4 = (7 * q + 3) + 1 := by ring
    have e3 : 7 * q + 3 = (7 * q + 2) + 1 := by ring
    have e2 : 7 * q + 2 = (7 * q + 1) + 1 := by ring
    have e1 : 7 * q + 1 = (7 * q) + 1 := by ring
    rw [e7, e6, e5, e4, e3, e2, e1]
    simp only [Nat.count_succ]
    simp [hQt0 q, hQf1 q, hQf2 q, hQt3 q, hQt4 q, hQf5 q, hQf6 q] <;> omega
  have hcount0 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) = 3 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : 7 * (q + 1) = 7 * q + 7 := by ring
      rw [e, hcount_step7 q, ih]
      ring
  have hcount3 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) = 3 * q + 1 := by
    intro q
    rw [hcount_step3 q, hcount0 q]
  have hcount4 : ∀ q : ℕ,
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) = 3 * q + 2 := by
    intro q
    rw [hcount_step4 q, hcount0 q]
  have hnth0 : ∀ q : ℕ,
      Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q) = 7 * q := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQt0 q)
    rw [hcount0 q] at h
    exact h
  have hnth1 : ∀ q : ℕ,
      Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q + 1) = 7 * q + 3 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQt3 q)
    rw [hcount3 q] at h
    exact h
  have hnth2 : ∀ q : ℕ,
      Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q + 2) = 7 * q + 4 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (hQt4 q)
    rw [hcount4 q] at h
    exact h
  have hPredEq :
      (fun j : ℕ => ∀ l < j, P11443610120869613213.f1 l < P11443610120869613213.f1 j) =
        (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    funext j
    exact propext (hP j)
  have ha_closed : ∀ m : ℕ, P11443610120869613213.a m =
      7 * ((m / 3 : ℕ) : ℤ) + 1 +
        (if m % 3 = 1 then (2 : ℤ) else if m % 3 = 2 then (3 : ℤ) else 0) := by
    intro m
    obtain ⟨q, s, hs, hm⟩ : ∃ q s : ℕ, s < 3 ∧ m = 3 * q + s :=
      ⟨m / 3, m % 3, Nat.mod_lt m (by norm_num), (Nat.div_add_mod m 3).symm⟩
    interval_cases s
    · subst hm
      simp only [add_zero]
      have hd : (3 * q) / 3 = q := by omega
      have hmm : (3 * q) % 3 = 0 := by omega
      simp only [P11443610120869613213.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hPredEq, hnth0 q, hf0 q, hd, hmm]
      norm_num <;> ring
    · subst hm
      have hd : (3 * q + 1) / 3 = q := by omega
      have hmm : (3 * q + 1) % 3 = 1 := by omega
      simp only [P11443610120869613213.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hPredEq, hnth1 q, hf3 q, hd, hmm]
      norm_num <;> ring
    · subst hm
      have hd : (3 * q + 2) / 3 = q := by omega
      have hmm : (3 * q + 2) % 3 = 2 := by omega
      simp only [P11443610120869613213.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hPredEq, hnth2 q, hf4 q, hd, hmm]
      norm_num <;> ring
  have hb0 : P17643466756452464864.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 3, 4, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P17643466756452464864.a] using h
  have hb1 : P17643466756452464864.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 3, 4, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P17643466756452464864.a] using h
  have hb2 : P17643466756452464864.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 3, 4, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P17643466756452464864.a] using h
  have hb3 : P17643466756452464864.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 3, 4, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P17643466756452464864.a] using h
  have hb_rec : ∀ m : ℕ, 4 ≤ m →
      P17643466756452464864.a m =
        P17643466756452464864.a (m - 1) + P17643466756452464864.a (m - 3) -
          P17643466756452464864.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1, 3, 4, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp only [P17643466756452464864.a]
    rw [h]
    simp [h1, h3, h4]
  have hb_closed : ∀ m : ℕ, P17643466756452464864.a m =
      7 * ((m / 3 : ℕ) : ℤ) + 1 +
        (if m % 3 = 1 then (2 : ℤ) else if m % 3 = 2 then (3 : ℤ) else 0) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> simp [hb0, hb1, hb2, hb3] <;> norm_num [hb0, hb1, hb2, hb3]
    · rw [hb_rec m (by omega), ih (m - 1) (by omega), ih (m - 3) (by omega),
        ih (m - 4) (by omega)]
      have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hcases with hc | hc | hc
      · have d1 : (m - 1) / 3 = m / 3 - 1 := by omega
        have mm1 : (m - 1) % 3 = 2 := by omega
        have d3 : (m - 3) / 3 = m / 3 - 1 := by omega
        have mm3 : (m - 3) % 3 = 0 := by omega
        have d4 : (m - 4) / 3 = m / 3 - 2 := by omega
        have mm4 : (m - 4) % 3 = 2 := by omega
        have hcast : (((m / 3 - 1 : ℕ)) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega
        have hcast2 : (((m / 3 - 2 : ℕ)) : ℤ) = ((m / 3 : ℕ) : ℤ) - 2 := by omega
        rw [d1, mm1, d3, mm3, d4, mm4, hc, hcast, hcast2]
        simp <;> ring
      · have d1 : (m - 1) / 3 = m / 3 := by omega
        have mm1 : (m - 1) % 3 = 0 := by omega
        have d3 : (m - 3) / 3 = m / 3 - 1 := by omega
        have mm3 : (m - 3) % 3 = 1 := by omega
        have d4 : (m - 4) / 3 = m / 3 - 1 := by omega
        have mm4 : (m - 4) % 3 = 0 := by omega
        have hcast : (((m / 3 - 1 : ℕ)) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega
        rw [d1, mm1, d3, mm3, d4, mm4, hc, hcast]
        simp <;> ring
      · have d1 : (m - 1) / 3 = m / 3 := by omega
        have mm1 : (m - 1) % 3 = 1 := by omega
        have d3 : (m - 3) / 3 = m / 3 - 1 := by omega
        have mm3 : (m - 3) % 3 = 2 := by omega
        have d4 : (m - 4) / 3 = m / 3 - 1 := by omega
        have mm4 : (m - 4) % 3 = 1 := by omega
        have hcast : (((m / 3 - 1 : ℕ)) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega
        rw [d1, mm1, d3, mm3, d4, mm4, hc, hcast]
        simp <;> ring
  have hR : A047343 (n + 1) = P17643466756452464864.a n := by
    simp [A047343]
  rw [hR, ha_closed n, hb_closed n]

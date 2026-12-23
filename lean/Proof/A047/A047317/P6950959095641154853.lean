import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047355(n+1)]` -/
theorem A047317.P6950959095641154853.correct : A047317.P6950959095641154853.Spec := by
  intro n
  classical
  set C : ℕ → ℕ := fun k => 7 * (k / 5) + (if k % 5 = 0 then 1 else if k % 5 = 1 then 2 else if k % 5 = 2 then 4 else if k % 5 = 3 then 5 else 6) with hCdef
  have hC_apply : ∀ k, C k = 7 * (k / 5) + (if k % 5 = 0 then 1 else if k % 5 = 1 then 2 else if k % 5 = 2 then 4 else if k % 5 = 3 then 5 else 6) := by
    intro k
    simp only [hCdef]
  have hb0 : A047355.P9536349142779926897.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) (n := 0) (by decide)
    simpa [A047355.P9536349142779926897.a] using h
  have hb1 : A047355.P9536349142779926897.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) (n := 1) (by decide)
    simpa [A047355.P9536349142779926897.a] using h
  have hb_step : ∀ m, 2 ≤ m → A047355.P9536349142779926897.a m = A047355.P9536349142779926897.a (m - 2) + 7 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) (n := m) (by simpa using hm)
    simp only [A047355.P9536349142779926897.a]
    rw [h]
    simp [show m - 2 < m by omega]
  have hb_formula : ∀ k, A047355.P9536349142779926897.a (2 * k) = 7 * k ∧ A047355.P9536349142779926897.a (2 * k + 1) = 7 * k + 3 := by
    intro k
    induction k with
    | zero =>
      constructor <;> simp [hb0, hb1]
    | succ k ih =>
      constructor
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, hb_step (2 * k + 2) (by omega)]
        have e2 : 2 * k + 2 - 2 = 2 * k := by omega
        rw [e2, ih.1]
        ring
      · have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
        rw [e, hb_step (2 * k + 1 + 2) (by omega)]
        have e2 : 2 * k + 1 + 2 - 2 = 2 * k + 1 := by omega
        rw [e2, ih.2]
        ring
  have hf1b : ∀ j, A047317.P6950959095641154853.f1 j = ((A047355.P9536349142779926897.a j : ℕ) : ℤ) := by
    intro j
    simp [A047317.P6950959095641154853.f1, A047355]
  have hp_iff : ∀ x : ℕ, (∀ j, A047317.P6950959095641154853.f1 j ≠ (x : ℤ)) ↔ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      have hmod : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      by_cases h0 : x % 7 = 0
      · exfalso
        apply h (2 * (x / 7))
        rw [hf1b, (hb_formula (x / 7)).1]
        have hx : 7 * (x / 7) = x := by omega
        rw [hx]
      · by_cases h3 : x % 7 = 3
        · exfalso
          apply h (2 * (x / 7) + 1)
          rw [hf1b, (hb_formula (x / 7)).2]
          have hx : 7 * (x / 7) + 3 = x := by omega
          rw [hx]
        · omega
    · intro hx j hj
      rw [hf1b] at hj
      have hbj : A047355.P9536349142779926897.a j = x := by exact_mod_cast hj
      have hmodj : j % 2 = 0 ∨ j % 2 = 1 := by
        have hlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
        omega
      rcases hmodj with hj2 | hj2
      · have ej : j = 2 * (j / 2) := by omega
        rw [ej, (hb_formula (j / 2)).1] at hbj
        have hxmod : x % 7 = 0 := by omega
        omega
      · have ej : j = 2 * (j / 2) + 1 := by omega
        rw [ej, (hb_formula (j / 2)).2] at hbj
        have hxmod : x % 7 = 3 := by omega
        omega
  have hcount : ∀ m, Nat.count (fun x : ℕ => ∀ j, A047317.P6950959095641154853.f1 j ≠ (x : ℤ)) m = m - (2 * (m / 7) + (if 0 < m % 7 then 1 else 0) + (if 3 < m % 7 then 1 else 0)) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm7 : m % 7 < 7 := Nat.mod_lt m (by norm_num)
      have hp_iff' : (∀ j, A047317.P6950959095641154853.f1 j ≠ (m : ℤ)) ↔ m % 7 ≠ 0 ∧ m % 7 ≠ 3 := by
        constructor
        · intro hh
          have hd := (hp_iff m).mp hh
          omega
        · intro hh
          apply (hp_iff m).mpr
          omega
      by_cases hp : ∀ j, A047317.P6950959095641154853.f1 j ≠ (m : ℤ)
      · rw [if_pos hp]
        have hpm := hp_iff'.mp hp
        split_ifs <;> omega
      · rw [if_neg hp]
        have hbad : m % 7 = 0 ∨ m % 7 = 3 := by
          by_contra hc
          push_neg at hc
          exact hp (hp_iff'.mpr hc)
        split_ifs <;> omega
  have hmod7 : ∀ q r : ℕ, r < 7 → (7 * q + r) % 7 = r := by
    intro q r hr
    omega
  have hdiv7 : ∀ q r : ℕ, r < 7 → (7 * q + r) / 7 = q := by
    intro q r hr
    omega
  have hr_cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    omega
  have hpC : ∀ j, A047317.P6950959095641154853.f1 j ≠ ((C n : ℕ) : ℤ) := by
    apply (hp_iff (C n)).mpr
    rcases hr_cases with hr | hr | hr | hr | hr
    · have hCn : C n = 7 * (n / 5) + 1 := by
        rw [hC_apply n, hr]
        simp
      rw [hCn, hmod7 (n / 5) 1 (by norm_num)]
      exact Or.inl rfl
    · have hCn : C n = 7 * (n / 5) + 2 := by
        rw [hC_apply n, hr]
        simp
      rw [hCn, hmod7 (n / 5) 2 (by norm_num)]
      exact Or.inr (Or.inl rfl)
    · have hCn : C n = 7 * (n / 5) + 4 := by
        rw [hC_apply n, hr]
        simp
      rw [hCn, hmod7 (n / 5) 4 (by norm_num)]
      exact Or.inr (Or.inr (Or.inl rfl))
    · have hCn : C n = 7 * (n / 5) + 5 := by
        rw [hC_apply n, hr]
        simp
      rw [hCn, hmod7 (n / 5) 5 (by norm_num)]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have hCn : C n = 7 * (n / 5) + 6 := by
        rw [hC_apply n, hr]
        simp
      rw [hCn, hmod7 (n / 5) 6 (by norm_num)]
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hcountC : Nat.count (fun x : ℕ => ∀ j, A047317.P6950959095641154853.f1 j ≠ (x : ℤ)) (C n) = n := by
    rcases hr_cases with hr | hr | hr | hr | hr
    · have hCn : C n = 7 * (n / 5) + 1 := by
        rw [hC_apply n, hr]
        simp
      have hn_eq : n = 5 * (n / 5) + 0 := by omega
      rw [hcount (C n), hCn, hmod7 (n / 5) 1 (by norm_num), hdiv7 (n / 5) 1 (by norm_num)]
      split_ifs <;> omega
    · have hCn : C n = 7 * (n / 5) + 2 := by
        rw [hC_apply n, hr]
        simp
      have hn_eq : n = 5 * (n / 5) + 1 := by omega
      rw [hcount (C n), hCn, hmod7 (n / 5) 2 (by norm_num), hdiv7 (n / 5) 2 (by norm_num)]
      split_ifs <;> omega
    · have hCn : C n = 7 * (n / 5) + 4 := by
        rw [hC_apply n, hr]
        simp
      have hn_eq : n = 5 * (n / 5) + 2 := by omega
      rw [hcount (C n), hCn, hmod7 (n / 5) 4 (by norm_num), hdiv7 (n / 5) 4 (by norm_num)]
      split_ifs <;> omega
    · have hCn : C n = 7 * (n / 5) + 5 := by
        rw [hC_apply n, hr]
        simp
      have hn_eq : n = 5 * (n / 5) + 3 := by omega
      rw [hcount (C n), hCn, hmod7 (n / 5) 5 (by norm_num), hdiv7 (n / 5) 5 (by norm_num)]
      split_ifs <;> omega
    · have hCn : C n = 7 * (n / 5) + 6 := by
        rw [hC_apply n, hr]
        simp
      have hn_eq : n = 5 * (n / 5) + 4 := by omega
      rw [hcount (C n), hCn, hmod7 (n / 5) 6 (by norm_num), hdiv7 (n / 5) 6 (by norm_num)]
      split_ifs <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, A047317.P6950959095641154853.f1 j ≠ (x : ℤ)) n = C n := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, A047317.P6950959095641154853.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha : A047317.P6950959095641154853.a n = C n := by
    simp only [A047317.P6950959095641154853.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hB0 : A047317.P6404990749782166978.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB1 : A047317.P6404990749782166978.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB2 : A047317.P6404990749782166978.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB3 : A047317.P6404990749782166978.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB4 : A047317.P6404990749782166978.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB5 : A047317.P6404990749782166978.a 5 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by decide)
    simpa [A047317.P6404990749782166978.a] using h
  have hB_step : ∀ m, 6 ≤ m → A047317.P6404990749782166978.a m = A047317.P6404990749782166978.a (m - 1) + A047317.P6404990749782166978.a (m - 5) - A047317.P6404990749782166978.a (m - 6) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := m) (by simpa using hm)
    simp only [A047317.P6404990749782166978.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 5 < m by omega, show m - 6 < m by omega]
  have hC_add5 : ∀ x, C (x + 5) = C x + 7 := by
    intro x
    rw [hC_apply (x + 5), hC_apply x]
    have hdiv : (x + 5) / 5 = x / 5 + 1 := by omega
    have hmod : (x + 5) % 5 = x % 5 := by omega
    rw [hdiv, hmod]
    ring
  have hE : ∀ k, A047317.P6404990749782166978.a k = ((C k : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · interval_cases k <;> simp [hB0, hB1, hB2, hB3, hB4, hB5, hC_apply]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
        rw [hB_step (m + 6) (by omega)]
        have e1 : m + 6 - 1 = m + 5 := by omega
        have e2 : m + 6 - 5 = m + 1 := by omega
        have e3 : m + 6 - 6 = m := by omega
        rw [e1, e2, e3, ih (m + 5) (by omega), ih (m + 1) (by omega), ih m (by omega)]
        have hC6 : C (m + 6) = C (m + 1) + 7 := by
          have h := hC_add5 (m + 1)
          have e : m + 1 + 5 = m + 6 := by omega
          rwa [e] at h
        have hC5 : C (m + 5) = C m + 7 := hC_add5 m
        rw [hC6, hC5]
        push_cast
        ring
  have hRHS : A047317 (n + 1) = A047317.P6404990749782166978.a n := by
    simp [A047317]
  rw [ha, hRHS, hE n]

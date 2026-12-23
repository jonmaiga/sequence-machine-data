import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val((2-n)²+1, 5)]` -/
theorem A047223.P16602827003184683219.correct : A047223.P16602827003184683219.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 5 ∣ l → 0 < SequenceMachineLib.valuation l 5 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hm_cast : ∀ j : ℕ, (((2 - (j : ℤ)) ^ 2 + 1).toNat : ℤ) = (2 - (j : ℤ)) ^ 2 + 1 := by
    intro j
    apply Int.toNat_of_nonneg
    positivity
  have hm_pos : ∀ j : ℕ, 0 < ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
    intro j
    have hc := hm_cast j
    have hpos : (0 : ℤ) < (2 - (j : ℤ)) ^ 2 + 1 := by positivity
    omega
  have hdvd5 : ∀ A B : ℤ, (5 : ℤ) ∣ 5 * A + B ↔ (5 : ℤ) ∣ B := by
    intro A B
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨t - A, by linarith⟩
    · intro h
      obtain ⟨t, ht⟩ := h
      exact ⟨A + t, by rw [ht]; ring⟩
  have hdiv_int : ∀ j : ℕ, (5 : ℤ) ∣ ((2 - (j : ℤ)) ^ 2 + 1) ↔ j % 5 = 0 ∨ j % 5 = 4 := by
    intro j
    have hr_lt : j % 5 < 5 := Nat.mod_lt j (by norm_num)
    have hj_nat : j = 5 * (j / 5) + j % 5 := by omega
    have hj_int : (j : ℤ) = 5 * ((j / 5 : ℕ) : ℤ) + ((j % 5 : ℕ) : ℤ) := by
      exact_mod_cast hj_nat
    have hexp : (2 - (j : ℤ)) ^ 2 + 1 =
        5 * (5 * ((j / 5 : ℕ) : ℤ) ^ 2 -
          2 * ((j / 5 : ℕ) : ℤ) * (2 - ((j % 5 : ℕ) : ℤ))) +
        ((2 - ((j % 5 : ℕ) : ℤ)) ^ 2 + 1) := by
      rw [hj_int]
      ring
    rw [hexp, hdvd5]
    have hrcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rcases hrcases with hr | hr | hr | hr | hr
    · rw [hr]
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        exact ⟨1, by norm_num⟩
    · rw [hr]
      constructor
      · intro hd
        exfalso
        obtain ⟨t, ht⟩ := hd
        norm_num at ht
        omega
      · intro h
        exfalso
        omega
    · rw [hr]
      constructor
      · intro hd
        exfalso
        obtain ⟨t, ht⟩ := hd
        norm_num at ht
        omega
      · intro h
        exfalso
        omega
    · rw [hr]
      constructor
      · intro hd
        exfalso
        obtain ⟨t, ht⟩ := hd
        norm_num at ht
        omega
      · intro h
        exfalso
        omega
    · rw [hr]
      constructor
      · intro _
        exact Or.inr rfl
      · intro _
        exact ⟨1, by norm_num⟩
  have hm_dvd : ∀ j : ℕ, 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat ↔ j % 5 = 0 ∨ j % 5 = 4 := by
    intro j
    have hiff : (5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat) ↔
        (5 : ℤ) ∣ ((2 - (j : ℤ)) ^ 2 + 1) := by
      rw [← hm_cast j]
      exact_mod_cast Int.natCast_dvd_natCast.symm
    rw [hiff]
    exact hdiv_int j
  have hv_eq0 : ∀ j : ℕ, SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 = 0 ↔
      ¬ 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
    intro j
    constructor
    · intro hv hd
      have hpos := hv_pos _ (hm_pos j) hd
      omega
    · intro hnd
      exact hv0 _ hnd
  have hP : ∀ j : ℕ, (P16602827003184683219.f1 j = P16602827003184683219.f2 j) ↔
      j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 := by
    intro j
    have hf1 : P16602827003184683219.f1 j = 0 := by
      simp [P16602827003184683219.f1]
    have hf2 : P16602827003184683219.f2 j =
        SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 := by
      simp [P16602827003184683219.f2]
    rw [hf1, hf2]
    constructor
    · intro h
      have hv0eq : SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 = 0 := h.symm
      have hnd := (hv_eq0 j).mp hv0eq
      have hnotbad : ¬ (j % 5 = 0 ∨ j % 5 = 4) := by
        intro hb
        exact hnd ((hm_dvd j).mpr hb)
      omega
    · intro hg
      have hnd : ¬ 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
        intro hd
        have hb := (hm_dvd j).mp hd
        omega
      exact ((hv_eq0 j).mpr hnd).symm
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P16602827003184683219.f1 j = P16602827003184683219.f2 j) m =
      m - (m + 4) / 5 - m / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 := (hP m).mp hif
        omega
      · have hmbad : m % 5 = 0 ∨ m % 5 = 4 := by
          have hnotgood : ¬ (m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3) := by
            intro hg
            exact hif ((hP m).mpr hg)
          omega
        omega
  have hc_good : (n + 1 + 2 * (n / 3)) % 5 = 1 ∨ (n + 1 + 2 * (n / 3)) % 5 = 2 ∨
      (n + 1 + 2 * (n / 3)) % 5 = 3 := by omega
  have hcount_n : Nat.count (fun j => P16602827003184683219.f1 j = P16602827003184683219.f2 j)
      (n + 1 + 2 * (n / 3)) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P16602827003184683219.f1 j = P16602827003184683219.f2 j) n =
      n + 1 + 2 * (n / 3) := by
    have hnth_count : Nat.nth (fun j => P16602827003184683219.f1 j = P16602827003184683219.f2 j)
        (Nat.count (fun j => P16602827003184683219.f1 j = P16602827003184683219.f2 j)
          (n + 1 + 2 * (n / 3))) = n + 1 + 2 * (n / 3) := by
      apply Nat.nth_count
      exact (hP _).mpr hc_good
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h1 : n / 3 * 3 ≤ n := by omega
      exact_mod_cast h1
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h2 : n < (n / 3 + 1) * 3 := by omega
      exact_mod_cast h2
  simp only [P16602827003184683219.a, A047223, A047223.P7534616584620956338.a,
    SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hfloor]
  push_cast
  ring

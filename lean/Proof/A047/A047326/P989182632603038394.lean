import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-val((2-n²)², 7)]` -/
theorem A047326.P989182632603038394.correct : A047326.P989182632603038394.Spec := by
  intro n
  have hval0 : ∀ L : ℕ, ¬ 7 ∣ L → SequenceMachineLib.valuation L 7 = 0 := by
    intro L hL
    conv_lhs => unfold SequenceMachineLib.valuation
    rw [dif_neg (fun hcond => hL hcond.2.2)]
  have hval_succ_of_dvd : ∀ L : ℕ, 0 < L → 7 ∣ L →
      SequenceMachineLib.valuation L 7 = SequenceMachineLib.valuation (L / 7) 7 + 1 := by
    intro L hpos hdvd
    conv_lhs => unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hpos, hdvd⟩]
  have hval_ge1 : ∀ L : ℕ, 0 < L → 7 ∣ L → 1 ≤ SequenceMachineLib.valuation L 7 := by
    intro L hpos hdvd
    rw [hval_succ_of_dvd L hpos hdvd]
    omega
  have hval_ge2 : ∀ L : ℕ, 0 < L → 49 ∣ L → 2 ≤ SequenceMachineLib.valuation L 7 := by
    intro L hpos h49
    have h7 : 7 ∣ L := dvd_trans (by norm_num) h49
    obtain ⟨k, hk⟩ := h49
    have h7div : 7 ∣ L / 7 := ⟨k, by rw [hk]; omega⟩
    have hposdiv : 0 < L / 7 := by rw [hk]; omega
    have hge1 := hval_ge1 (L / 7) hposdiv h7div
    rw [hval_succ_of_dvd L hpos h7]
    omega
  have hdecomp : ∀ j : ℕ, ∃ s : ℤ,
      2 - (j : ℤ) ^ 2 = (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) + 7 * s := by
    intro j
    refine ⟨-(((j / 7 : ℕ) : ℤ)) * ((j : ℤ) + (((j % 7 : ℕ) : ℤ))), ?_⟩
    have hnat : j % 7 + 7 * (j / 7) = j := Nat.mod_add_div j 7
    have hj : (j : ℤ) = (((j % 7 : ℕ) : ℤ)) + 7 * (((j / 7 : ℕ) : ℤ)) := by
      exact_mod_cast hnat.symm
    rw [hj]
    ring
  have hbase_dvd_iff : ∀ j : ℕ, (7 : ℤ) ∣ (2 - (j : ℤ) ^ 2) ↔
      (7 : ℤ) ∣ (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) := by
    intro j
    obtain ⟨s, hs⟩ := hdecomp j
    rw [hs]
    have hterm : (7 : ℤ) ∣ 7 * s := ⟨s, rfl⟩
    constructor
    · intro h
      have h1 := dvd_sub h hterm
      simpa using h1
    · intro h
      exact dvd_add h hterm
  have hsq_dvd_iff : ∀ j : ℕ, (7 : ℤ) ∣ (2 - (j : ℤ) ^ 2) ^ 2 ↔
      (7 : ℤ) ∣ (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) ^ 2 := by
    intro j
    obtain ⟨s, hs⟩ := hdecomp j
    have hsq : (2 - (j : ℤ) ^ 2) ^ 2 = (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) ^ 2 +
        7 * (2 * (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) * s + 7 * s ^ 2) := by
      rw [hs]
      ring
    rw [hsq]
    have hterm : (7 : ℤ) ∣ 7 * (2 * (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) * s + 7 * s ^ 2) := ⟨_, rfl⟩
    constructor
    · intro h
      have h1 := dvd_sub h hterm
      simpa using h1
    · intro h
      exact dvd_add h hterm
  have hAbase : ∀ j : ℕ, ((7 : ℤ) ∣ (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) ↔ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    set r := j % 7 with hrdef
    have hr : r < 7 := by
      rw [hrdef]
      exact Nat.mod_lt _ (by norm_num)
    interval_cases r <;> decide
  have hAsq : ∀ j : ℕ, ((7 : ℤ) ∣ (2 - (((j % 7 : ℕ) : ℤ)) ^ 2) ^ 2 ↔ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    set r := j % 7 with hrdef
    have hr : r < 7 := by
      rw [hrdef]
      exact Nat.mod_lt _ (by norm_num)
    interval_cases r <;> decide
  have hLj_dvd : ∀ j : ℕ, 7 ∣ ((2 - (j : ℤ) ^ 2) ^ 2).toNat ↔ j % 7 = 3 ∨ j % 7 = 4 := by
    intro j
    have hcast : (((2 - (j : ℤ) ^ 2) ^ 2).toNat : ℤ) = (2 - (j : ℤ) ^ 2) ^ 2 :=
      Int.toNat_of_nonneg (by positivity)
    have h1 : (7 ∣ ((2 - (j : ℤ) ^ 2) ^ 2).toNat) ↔ (7 : ℤ) ∣ (2 - (j : ℤ) ^ 2) ^ 2 := by
      constructor
      · intro h
        have h2 : (7 : ℤ) ∣ (((2 - (j : ℤ) ^ 2) ^ 2).toNat : ℤ) := by exact_mod_cast h
        rw [hcast] at h2
        exact h2
      · intro h
        rw [← hcast] at h
        exact_mod_cast h
    exact h1.trans ((hsq_dvd_iff j).trans (hAsq j))
  have hLj49 : ∀ j : ℕ, j % 7 = 3 ∨ j % 7 = 4 → 49 ∣ ((2 - (j : ℤ) ^ 2) ^ 2).toNat := by
    intro j hj
    have hbase : (7 : ℤ) ∣ (2 - (j : ℤ) ^ 2) :=
      (hbase_dvd_iff j).mpr ((hAbase j).mpr hj)
    obtain ⟨k, hk⟩ := hbase
    have hcast : (((2 - (j : ℤ) ^ 2) ^ 2).toNat : ℤ) = (2 - (j : ℤ) ^ 2) ^ 2 :=
      Int.toNat_of_nonneg (by positivity)
    have hint : (49 : ℤ) ∣ (((2 - (j : ℤ) ^ 2) ^ 2).toNat : ℤ) := by
      rw [hcast, hk]
      exact ⟨k ^ 2, by ring⟩
    exact_mod_cast hint
  have hLjpos : ∀ j : ℕ, 0 < ((2 - (j : ℤ) ^ 2) ^ 2).toNat := by
    intro j
    have hne : (2 - (j : ℤ) ^ 2) ≠ 0 := by
      intro hzero
      have hsq : (j : ℤ) ^ 2 = 2 := by linarith
      rcases lt_or_ge j 2 with hj | hj
      · interval_cases j <;> norm_num at hsq
      · have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
        have h4 : (4 : ℤ) ≤ (j : ℤ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hj2) (sub_nonneg.mpr hj2), hj2]
        omega
    have hnn : (0 : ℤ) ≤ (2 - (j : ℤ) ^ 2) ^ 2 := by positivity
    have hne2 : (2 - (j : ℤ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hposint : 0 < (2 - (j : ℤ) ^ 2) ^ 2 := lt_of_le_of_ne hnn (Ne.symm hne2)
    have hcast : (((2 - (j : ℤ) ^ 2) ^ 2).toNat : ℤ) = (2 - (j : ℤ) ^ 2) ^ 2 :=
      Int.toNat_of_nonneg (by positivity)
    omega
  have hf1_eq : ∀ j : ℕ, P989182632603038394.f1 j =
      (j : ℤ) - (SequenceMachineLib.valuation ((2 - (j : ℤ) ^ 2) ^ 2).toNat 7 : ℤ) := by
    intro j
    simp only [P989182632603038394.f1, SequenceMachineLib.memo_apply]
  have hf1_le : ∀ j : ℕ, P989182632603038394.f1 j ≤ (j : ℤ) := by
    intro j
    rw [hf1_eq]
    omega
  have hf1_of_not : ∀ j : ℕ, j % 7 ≠ 3 → j % 7 ≠ 4 → P989182632603038394.f1 j = (j : ℤ) := by
    intro j h3 h4
    have hnotdvd : ¬ 7 ∣ ((2 - (j : ℤ) ^ 2) ^ 2).toNat := by
      intro hd
      rcases (hLj_dvd j).mp hd with h | h
      · exact h3 h
      · exact h4 h
    rw [hf1_eq, hval0 _ hnotdvd]
    simp only [Nat.cast_zero, sub_zero]
  have hf1_le_bad : ∀ j : ℕ, j % 7 = 3 ∨ j % 7 = 4 →
      P989182632603038394.f1 j ≤ (j : ℤ) - 2 := by
    intro j hj
    rw [hf1_eq]
    have hge := hval_ge2 _ (hLjpos j) (hLj49 j hj)
    have hcastge : (2 : ℤ) ≤
        (SequenceMachineLib.valuation ((2 - (j : ℤ) ^ 2) ^ 2).toNat 7 : ℤ) := by
      exact_mod_cast hge
    omega
  have hP : ∀ j : ℕ, (∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) ↔
      j % 7 ≠ 3 ∧ j % 7 ≠ 4 := by
    intro j
    constructor
    · intro hj
      constructor
      · intro hj3
        have hprev := hf1_of_not (j - 1) (by omega) (by omega)
        have hlt := hj (j - 1) (by omega)
        rw [hprev] at hlt
        have hle := hf1_le_bad j (Or.inl hj3)
        omega
      · intro hj4
        have hprev := hf1_of_not (j - 2) (by omega) (by omega)
        have hlt := hj (j - 2) (by omega)
        rw [hprev] at hlt
        have hle := hf1_le_bad j (Or.inr hj4)
        omega
    · intro hj l hl
      rw [hf1_of_not j hj.1 hj.2]
      have hle := hf1_le l
      omega
  have hcount7 : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (m + 7) =
        Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) m + 5 := by
    intro m
    have hm : m % 7 < 7 := Nat.mod_lt _ (by norm_num)
    set r := m % 7 with hrdef
    interval_cases r <;> simp [Nat.count_succ, hP, Nat.add_mod, ← hrdef] <;> omega
  have hcount_shift : ∀ q t : ℕ,
      Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + t) =
        5 * q + Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) t := by
    intro q
    induction q with
    | zero =>
      intro t
      simp only [mul_zero, zero_add]
    | succ q ih =>
      intro t
      have hidx : 7 * (q + 1) + t = (7 * q + t) + 7 := by ring
      rw [hidx, hcount7, ih t]
      ring
  have hp0 : ∀ l < 0, P989182632603038394.f1 l < P989182632603038394.f1 0 :=
    (hP 0).mpr ⟨by decide, by decide⟩
  have hp1 : ∀ l < 1, P989182632603038394.f1 l < P989182632603038394.f1 1 :=
    (hP 1).mpr ⟨by decide, by decide⟩
  have hp2 : ∀ l < 2, P989182632603038394.f1 l < P989182632603038394.f1 2 :=
    (hP 2).mpr ⟨by decide, by decide⟩
  have hp3 : ¬ ∀ l < 3, P989182632603038394.f1 l < P989182632603038394.f1 3 :=
    fun h => ((hP 3).mp h).1 (by decide)
  have hp4 : ¬ ∀ l < 4, P989182632603038394.f1 l < P989182632603038394.f1 4 :=
    fun h => ((hP 4).mp h).2 (by decide)
  have hp5 : ∀ l < 5, P989182632603038394.f1 l < P989182632603038394.f1 5 :=
    (hP 5).mpr ⟨by decide, by decide⟩
  have hc0 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 0 = 0 := rfl
  have hc1 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 1 = 1 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 0
    rw [if_pos hp0, hc0] at h
    exact h
  have hc2 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 2 = 2 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 1
    rw [if_pos hp1, hc1] at h
    exact h
  have hc3 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 3 = 3 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 2
    rw [if_pos hp2, hc2] at h
    exact h
  have hc4 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 4 = 3 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 3
    rw [if_neg hp3, hc3] at h
    exact h
  have hc5 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 5 = 3 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 4
    rw [if_neg hp4, hc4] at h
    exact h
  have hc6 : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 6 = 4 := by
    have h := Nat.count_succ (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) 5
    rw [if_pos hp5, hc5] at h
    exact h
  have ha_eq_of : ∀ m : ℕ, m % 7 ≠ 3 → m % 7 ≠ 4 →
      Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) m = n →
      P989182632603038394.a n = (m : ℤ) := by
    intro m h3 h4 hc
    have hnth : Nat.nth (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) n = m := by
      rw [← hc]
      exact Nat.nth_count ((hP m).mpr ⟨h3, h4⟩)
    simp only [P989182632603038394.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth]
    exact hf1_of_not m h3 h4
  have hB0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hB1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0]
  have hB2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1]
  have hB3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2]
  have hB4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2, hB3]
  have hB5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hB0, hB1, hB2, hB3, hB4]
  have hBshift : ∀ k : ℕ,
      SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k + 5) =
        SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] k + 7 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        norm_num [hB5, hB0]
      · have hlag := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (k + 5)
          (by show 6 ≤ k + 5; omega) (by show 7 ≤ k + 5 + 1; omega)
        have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := rfl
        rw [hlen] at hlag
        have hi0 : k + 5 - (0 + 1) = k + 4 := by omega
        have hi1 : k + 5 - (1 + 1) = k + 3 := by omega
        have hi2 : k + 5 - (2 + 1) = k + 2 := by omega
        have hi3 : k + 5 - (3 + 1) = k + 1 := by omega
        have hi4 : k + 5 - (4 + 1) = k := by omega
        have hi5 : k + 5 - (5 + 1) = k - 1 := by omega
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hi0, hi1, hi2, hi3, hi4, hi5] at hlag
        norm_num at hlag
        have ihk := ih (k - 1) (by omega)
        rw [show k - 1 + 5 = k + 4 by omega] at ihk
        linarith [hlag, ihk]
  have hB_block : ∀ q t : ℕ,
      SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q + t) =
        7 * (q : ℤ) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] t := by
    intro q
    induction q with
    | zero =>
      intro t
      simp only [mul_zero, zero_add, Nat.cast_zero, mul_zero, zero_add]
    | succ q ih =>
      intro t
      have hidx : 5 * (q + 1) + t = (5 * q + t) + 5 := by ring
      rw [hidx, hBshift, ih t]
      push_cast
      ring
  have hRhsEq : A047326 (n + 1) =
      SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    simp only [A047326, A047326.P10885686397017012037.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hn5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  set q := n / 5 with hqdef
  set r := n % 5 with hrdef
  have hn_eq : n = 5 * q + r := by omega
  interval_cases r
  · have hcount : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + 0) = n := by
      rw [hcount_shift, hc0]
      omega
    have ha := ha_eq_of (7 * q + 0) (by omega) (by omega) hcount
    rw [ha, hRhsEq, hn_eq, hB_block, hB0]
    push_cast
    ring
  · have hcount : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + 1) = n := by
      rw [hcount_shift, hc1]
      omega
    have ha := ha_eq_of (7 * q + 1) (by omega) (by omega) hcount
    rw [ha, hRhsEq, hn_eq, hB_block, hB1]
    push_cast
    ring
  · have hcount : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + 2) = n := by
      rw [hcount_shift, hc2]
      omega
    have ha := ha_eq_of (7 * q + 2) (by omega) (by omega) hcount
    rw [ha, hRhsEq, hn_eq, hB_block, hB2]
    push_cast
    ring
  · have hcount : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + 5) = n := by
      rw [hcount_shift, hc5]
      omega
    have ha := ha_eq_of (7 * q + 5) (by omega) (by omega) hcount
    rw [ha, hRhsEq, hn_eq, hB_block, hB3]
    push_cast
    ring
  · have hcount : Nat.count (fun j => ∀ l < j, P989182632603038394.f1 l < P989182632603038394.f1 j) (7 * q + 6) = n := by
      rw [hcount_shift, hc6]
      omega
    have ha := ha_eq_of (7 * q + 6) (by omega) (by omega) hcount
    rw [ha, hRhsEq, hn_eq, hB_block, hB4]
    push_cast
    ring

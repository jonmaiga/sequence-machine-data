import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[A280193(n)²]+n]` -/
theorem A047316.P11609912679097327806.correct : A047316.P11609912679097327806.Spec := by
  intro N
  classical
  have hnU0 : ([1, -1, 1] : List ℤ).getD 0 0 = 1 := by decide
  have hnU1 : ([1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hnU2 : ([1, -1, 1] : List ℤ).getD 2 0 = 1 := by decide
  have hdU1 : ([1, 0, -1] : List ℤ).getD 1 0 = 0 := by decide
  have hdU2 : ([1, 0, -1] : List ℤ).getD 2 0 = -1 := by decide
  have hlenU : ([1, 0, -1] : List ℤ).length = 3 := rfl
  have hnV0 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 0 0 = 0 := by decide
  have hnV1 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 1 0 = 2 := by decide
  have hnV2 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 2 0 = 2 := by decide
  have hnV3 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hnV4 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have hnV5 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have hdV1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hdV2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have hdV3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have hdV4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have hdV5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have hdV6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hlenV : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
  have hu_eq : ∀ n, A280193 n = SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] n := by
    intro n
    simp [A280193, A280193.P18260406305001419357.a]
  have hv_target : ∀ n, A047316 (n + 1) =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047316, A047316.P10320612692205538692.a]
  have hu0 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnU0]
  have hu1 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 1 = -1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnU1, hdU1, hu0]
  have hu2 : SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnU2, hdU2, hdU1, hu0, hu1]
  have hv0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV0]
  have hv1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV1, hdV1, hv0]
  have hv2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV2, hdV2, hdV1, hv0, hv1]
  have hv3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV3, hdV3, hdV2, hdV1, hv0, hv1, hv2]
  have hv4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV4, hdV4, hdV3, hdV2, hdV1, hv0, hv1, hv2, hv3]
  have hv5 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hnV5, hdV5, hdV4, hdV3, hdV2, hdV1, hv0, hv1, hv2, hv3, hv4]
  have hu_rec : ∀ n, 3 ≤ n →
      SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] n =
        SequenceMachineLib.ogf [1, -1, 1] [1, 0, -1] (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, -1, 1] [1, 0, -1] n
      (by show 3 ≤ n; exact hn) (by show 3 ≤ n + 1; omega)
    norm_num [hlenU, Finset.sum_range_succ, hdU1, hdU2] at h
    omega
  have hu_formula : ∀ n, A280193 n =
      if n = 0 then (1 : ℤ) else if n % 2 = 1 then -1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> simp [hu_eq, hu0, hu1, hu2]
      · have hn3 : 3 ≤ n := by omega
        rw [hu_eq n, hu_rec n hn3, ← hu_eq (n - 2), ih (n - 2) (by omega)]
        split_ifs <;> omega
  have hv_lag : ∀ n, 6 ≤ n →
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
        SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
        SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
      (by show 6 ≤ n; exact hn) (by show 7 ≤ n + 1; omega)
    norm_num [hlenV, Finset.sum_range_succ, hdV1, hdV2, hdV3, hdV4, hdV5, hdV6] at h
    omega
  have hv_shift : ∀ n,
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n + 5) =
        SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n + 7 := by
    intro n
    induction n with
    | zero =>
      norm_num [hv5, hv0]
    | succ n ih =>
      have hr := hv_lag (n + 6) (by omega)
      rw [show n + 6 - 1 = n + 5 by omega, show n + 6 - 5 = n + 1 by omega,
        show n + 6 - 6 = n by omega] at hr
      have e1 : n + 1 + 5 = n + 6 := by omega
      rw [e1]
      omega
  set F1 : ℕ → ℤ := P11609912679097327806.f1 with hF1def
  have hf2_eq : ∀ n, P11609912679097327806.f2 n = (A280193 n) ^ 2 := by
    intro n
    simp [P11609912679097327806.f2]
  have hf2_odd : ∀ {k : ℕ}, k % 2 = 1 → P11609912679097327806.f2 k = 1 := by
    intro k hk
    rw [hf2_eq k, hu_formula k]
    simp [show k ≠ 0 by omega, hk]
  have hf2_even : ∀ {k : ℕ}, k ≠ 0 → k % 2 = 0 → P11609912679097327806.f2 k = 4 := by
    intro k hk0 hk
    rw [hf2_eq k, hu_formula k]
    norm_num [hk0, show ¬ k % 2 = 1 by omega]
  have hF1_formula : ∀ n, F1 n =
      if n % 2 = 0 then 7 * ((n / 2 : ℕ) : ℤ) + 1 else 7 * ((n / 2 : ℕ) : ℤ) + 3 := by
    intro n
    induction n with
    | zero =>
      have hf20 : P11609912679097327806.f2 0 = 1 := by
        rw [hf2_eq 0, hu_formula 0]
        norm_num
      norm_num [hF1def, P11609912679097327806.f1, Finset.sum_range_succ, hf20]
    | succ n ih =>
      have hstep : F1 (n + 1) = F1 n + P11609912679097327806.f2 (n + 1) + 1 := by
        simp only [hF1def, P11609912679097327806.f1, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ]
        omega
      rw [hstep, ih]
      by_cases hev : n % 2 = 0
      · rw [hf2_odd (k := n + 1) (by omega), if_pos hev,
          if_neg (by omega : ¬ (n + 1) % 2 = 0), show (n + 1) / 2 = n / 2 by omega]
        omega
      · have hodd : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (show 0 < 2 by norm_num)
          omega
        rw [hf2_even (k := n + 1) (by omega) (by omega), if_neg hev,
          if_pos (by omega : (n + 1) % 2 = 0), show (n + 1) / 2 = n / 2 + 1 by omega]
        omega
  set p : ℕ → Prop := fun x => ∀ j, F1 j ≠ (x : ℤ) with hpdef
  have hp_iff : ∀ x : ℕ, p x ↔ x % 7 ≠ 1 ∧ x % 7 ≠ 3 := by
    intro x
    simp only [hpdef]
    constructor
    · intro h
      constructor
      · intro hxmod
        have hfx := hF1_formula (2 * (x / 7))
        rw [if_pos (by omega : (2 * (x / 7)) % 2 = 0),
          show (2 * (x / 7)) / 2 = x / 7 by omega] at hfx
        apply h (2 * (x / 7))
        rw [hfx]
        have hnat := Nat.div_add_mod x 7
        rw [hxmod] at hnat
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 1 := by
          exact_mod_cast hnat.symm
        exact hxeq.symm
      · intro hxmod
        have hfx := hF1_formula (2 * (x / 7) + 1)
        rw [if_neg (by omega : ¬ (2 * (x / 7) + 1) % 2 = 0),
          show (2 * (x / 7) + 1) / 2 = x / 7 by omega] at hfx
        apply h (2 * (x / 7) + 1)
        rw [hfx]
        have hnat := Nat.div_add_mod x 7
        rw [hxmod] at hnat
        have hxeq : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 3 := by
          exact_mod_cast hnat.symm
        exact hxeq.symm
    · intro hx j hj
      rw [hF1_formula j] at hj
      by_cases hev : j % 2 = 0
      · rw [if_pos hev] at hj
        apply hx.1
        have hnat : x = 7 * (j / 2) + 1 := by exact_mod_cast hj.symm
        omega
      · rw [if_neg hev] at hj
        apply hx.2
        have hnat : x = 7 * (j / 2) + 3 := by exact_mod_cast hj.symm
        omega
  set c : ℕ → ℕ := fun n => 7 * (n / 5) +
    (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else if n % 5 = 2 then 4 else
      if n % 5 = 3 then 5 else 6) with hcdef2
  have hc : ∀ n, c n = 7 * (n / 5) +
      (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else if n % 5 = 2 then 4 else
        if n % 5 = 3 then 5 else 6) := by
    intro n
    simp [hcdef2]
  have hc_succ : ∀ n, c n < c (n + 1) := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
      omega
    rcases hr with hr | hr | hr | hr | hr
    · have e1 : (n + 1) / 5 = n / 5 := by omega
      have e2 : (n + 1) % 5 = 1 := by omega
      have cn : c n = 7 * (n / 5) + 0 := by rw [hc n, hr]; norm_num
      have cn1 : c (n + 1) = 7 * (n / 5) + 2 := by rw [hc (n + 1), e1, e2]; norm_num
      rw [cn, cn1]; omega
    · have e1 : (n + 1) / 5 = n / 5 := by omega
      have e2 : (n + 1) % 5 = 2 := by omega
      have cn : c n = 7 * (n / 5) + 2 := by rw [hc n, hr]; norm_num
      have cn1 : c (n + 1) = 7 * (n / 5) + 4 := by rw [hc (n + 1), e1, e2]; norm_num
      rw [cn, cn1]; omega
    · have e1 : (n + 1) / 5 = n / 5 := by omega
      have e2 : (n + 1) % 5 = 3 := by omega
      have cn : c n = 7 * (n / 5) + 4 := by rw [hc n, hr]; norm_num
      have cn1 : c (n + 1) = 7 * (n / 5) + 5 := by rw [hc (n + 1), e1, e2]; norm_num
      rw [cn, cn1]; omega
    · have e1 : (n + 1) / 5 = n / 5 := by omega
      have e2 : (n + 1) % 5 = 4 := by omega
      have cn : c n = 7 * (n / 5) + 5 := by rw [hc n, hr]; norm_num
      have cn1 : c (n + 1) = 7 * (n / 5) + 6 := by rw [hc (n + 1), e1, e2]; norm_num
      rw [cn, cn1]; omega
    · have e1 : (n + 1) / 5 = n / 5 + 1 := by omega
      have e2 : (n + 1) % 5 = 0 := by omega
      have cn : c n = 7 * (n / 5) + 6 := by rw [hc n, hr]; norm_num
      have cn1 : c (n + 1) = 7 * (n / 5 + 1) + 0 := by rw [hc (n + 1), e1, e2]; norm_num
      rw [cn, cn1]; omega
  have hc_mono : StrictMono c := by
    first
      | exact strictMono_nat_of_lt_succ hc_succ
  have hc_shift : ∀ k, c (k + 5) = c k + 7 := by
    intro k
    rw [hc (k + 5), hc k, show (k + 5) / 5 = k / 5 + 1 by omega,
      show (k + 5) % 5 = k % 5 by omega]
    omega
  have hcrange : Set.range c = {x | p x} := by
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, rfl⟩
      apply (hp_iff (c n)).mpr
      have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
        have hlt := Nat.mod_lt n (show 0 < 5 by norm_num)
        omega
      have hres : (c n) % 7 = 0 ∨ (c n) % 7 = 2 ∨ (c n) % 7 = 4 ∨
          (c n) % 7 = 5 ∨ (c n) % 7 = 6 := by
        rcases hcases with hr | hr | hr | hr | hr <;> rw [hc n, hr] <;> norm_num <;> omega
      rcases hres with h | h | h | h | h <;> omega
    · intro hx
      have hxres := (hp_iff x).mp hx
      have hr7 : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hr7 with hr | hr | hr | hr | hr
      · refine ⟨5 * (x / 7) + 0, ?_⟩
        have hdiv : (5 * (x / 7) + 0) / 5 = x / 7 := by omega
        have hmod : (5 * (x / 7) + 0) % 5 = 0 := by omega
        have hxeq : x = 7 * (x / 7) + 0 := by
          have h := Nat.div_add_mod x 7
          rw [hr] at h
          omega
        rw [hc, hdiv, hmod]
        norm_num
        omega
      · refine ⟨5 * (x / 7) + 1, ?_⟩
        have hdiv : (5 * (x / 7) + 1) / 5 = x / 7 := by omega
        have hmod : (5 * (x / 7) + 1) % 5 = 1 := by omega
        have hxeq : x = 7 * (x / 7) + 2 := by
          have h := Nat.div_add_mod x 7
          rw [hr] at h
          omega
        rw [hc, hdiv, hmod]
        norm_num
        omega
      · refine ⟨5 * (x / 7) + 2, ?_⟩
        have hdiv : (5 * (x / 7) + 2) / 5 = x / 7 := by omega
        have hmod : (5 * (x / 7) + 2) % 5 = 2 := by omega
        have hxeq : x = 7 * (x / 7) + 4 := by
          have h := Nat.div_add_mod x 7
          rw [hr] at h
          omega
        rw [hc, hdiv, hmod]
        norm_num
        omega
      · refine ⟨5 * (x / 7) + 3, ?_⟩
        have hdiv : (5 * (x / 7) + 3) / 5 = x / 7 := by omega
        have hmod : (5 * (x / 7) + 3) % 5 = 3 := by omega
        have hxeq : x = 7 * (x / 7) + 5 := by
          have h := Nat.div_add_mod x 7
          rw [hr] at h
          omega
        rw [hc, hdiv, hmod]
        norm_num
        omega
      · refine ⟨5 * (x / 7) + 4, ?_⟩
        have hdiv : (5 * (x / 7) + 4) / 5 = x / 7 := by omega
        have hmod : (5 * (x / 7) + 4) % 5 = 4 := by omega
        have hxeq : x = 7 * (x / 7) + 6 := by
          have h := Nat.div_add_mod x 7
          rw [hr] at h
          omega
        rw [hc, hdiv, hmod]
        norm_num
        omega
  have hinf : {x | p x}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k) ?_ ?_
    · intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    · intro k
      show p (7 * k)
      apply (hp_iff (7 * k)).mpr
      constructor <;> omega
  have hnth_mono : StrictMono (Nat.nth p) := by
    first
      | exact Nat.nth_strictMono_of_infinite hinf
      | exact Nat.strictMono_nth_of_infinite hinf
      | exact strictMonoOn_univ.mp (Nat.nth_strictMonoOn_of_infinite hinf)
      | exact strictMonoOn_univ.mp (Nat.strictMonoOn_nth_of_infinite hinf)
      | exact Nat.nth_strictMono hinf
  have huniq : ∀ n, c n = Nat.nth p n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hmemc : c n ∈ Set.range (Nat.nth p) := by
        rw [Nat.range_nth_of_infinite hinf, ← hcrange]
        exact ⟨n, rfl⟩
      obtain ⟨k, hk⟩ := hmemc
      have hmemn : Nat.nth p n ∈ Set.range c := by
        rw [hcrange, ← Nat.range_nth_of_infinite hinf]
        exact ⟨n, rfl⟩
      obtain ⟨l, hl⟩ := hmemn
      rcases lt_trichotomy k n with hkn | hkn | hkn
      · have hlt := hc_mono hkn
        rw [ih k hkn, hk] at hlt
        exact absurd hlt (lt_irrefl _)
      · subst hkn
        exact hk.symm
      · have hlt1 := hnth_mono hkn
        rw [hk] at hlt1
        rcases lt_trichotomy l n with hln | hln | hln
        · have hleq : l = n := by
            apply hnth_mono.injective
            rw [← ih l hln, hl]
          omega
        · subst hln
          rw [hl] at hlt1
          exact absurd hlt1 (lt_irrefl _)
        · have hlt2 := hc_mono hln
          rw [hl] at hlt2
          omega
  have ha_eq : ∀ n, P11609912679097327806.a n = Nat.nth p n := by
    intro n
    simp [P11609912679097327806.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpdef, hF1def]
  have ha_c : ∀ n, P11609912679097327806.a n = c n := by
    intro n
    rw [ha_eq n, ← huniq n]
  have hv_eq_c : ∀ n,
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = (c n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [hc, hv0, hv1, hv2, hv3, hv4]
      · have hn5 : n = (n - 5) + 5 := by omega
        rw [hn5, hv_shift (n - 5), ih (n - 5) (by omega), hc_shift (n - 5)]
        omega
  rw [ha_c N, hv_target N, hv_eq_c N]

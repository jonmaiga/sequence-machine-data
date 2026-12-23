import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+2-((n+2)%7)!]` -/
theorem A047335.P7526033917775806500.correct : A047335.P7526033917775806500.Spec := by
  have hf_eq : ∀ j, P7526033917775806500.f1 j = (((j + 2 : ℕ) : ℤ)) - (Nat.factorial ((j + 2) % 7) : ℤ) := by
    intro j
    simp [P7526033917775806500.f1]
  have hdecomp : ∀ j, (((j + 2 : ℕ) : ℤ)) = 7 * ((((j + 2) / 7 : ℕ) : ℤ)) + ((((j + 2) % 7 : ℕ) : ℤ)) := by
    intro j
    have hnat : j + 2 = 7 * ((j + 2) / 7) + (j + 2) % 7 := by omega
    exact_mod_cast hnat
  have hf_le : ∀ j, P7526033917775806500.f1 j ≤ 7 * ((((j + 2) / 7 : ℕ) : ℤ)) := by
    intro j
    have hdec := hdecomp j
    have hr_cases : (j + 2) % 7 = 0 ∨ (j + 2) % 7 = 1 ∨ (j + 2) % 7 = 2 ∨ (j + 2) % 7 = 3 ∨ (j + 2) % 7 = 4 ∨ (j + 2) % 7 = 5 ∨ (j + 2) % 7 = 6 := by
      have hlt7 : (j + 2) % 7 < 7 := Nat.mod_lt _ (by norm_num)
      omega
    rw [hf_eq j]
    rcases hr_cases with hr | hr | hr | hr | hr | hr | hr <;> rw [hr] at hdec ⊢ <;> norm_num at ⊢ <;> omega
  have hf_mod0 : ∀ j, (j + 2) % 7 = 0 → P7526033917775806500.f1 j = 7 * ((((j + 2) / 7 : ℕ) : ℤ)) - 1 := by
    intro j hr
    have hfact : Nat.factorial 0 = 1 := by decide
    rw [hf_eq j, hr, hfact, hdecomp j, hr]
    push_cast
    ring
  have hf_mod1 : ∀ j, (j + 2) % 7 = 1 → P7526033917775806500.f1 j = 7 * ((((j + 2) / 7 : ℕ) : ℤ)) := by
    intro j hr
    have hfact : Nat.factorial 1 = 1 := by decide
    rw [hf_eq j, hr, hfact, hdecomp j, hr]
    push_cast
    ring
  have hf5 : ∀ q, P7526033917775806500.f1 (7 * q + 5) = 7 * (q : ℤ) + 6 := by
    intro q
    have hmod : (7 * q + 5 + 2) % 7 = 0 := by omega
    have hdiv : (7 * q + 5 + 2) / 7 = q + 1 := by omega
    rw [hf_mod0 _ hmod, hdiv]
    push_cast
    ring
  have hf6 : ∀ q, P7526033917775806500.f1 (7 * q + 6) = 7 * (q : ℤ) + 7 := by
    intro q
    have hmod : (7 * q + 6 + 2) % 7 = 1 := by omega
    have hdiv : (7 * q + 6 + 2) / 7 = q + 1 := by omega
    rw [hf_mod1 _ hmod, hdiv]
    push_cast
    ring
  have hrec_iff : ∀ j, (∀ l < j, P7526033917775806500.f1 l < P7526033917775806500.f1 j) ↔ j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
    intro j
    constructor
    · intro hrec
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      have hjpos : 0 < j := by omega
      have hr_cases : (j + 2) % 7 = 0 ∨ (j + 2) % 7 = 1 ∨ (j + 2) % 7 = 2 ∨ (j + 2) % 7 = 3 ∨ (j + 2) % 7 = 4 ∨ (j + 2) % 7 = 5 ∨ (j + 2) % 7 = 6 := by
        have hlt7 : (j + 2) % 7 < 7 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hr_cases with hr | hr | hr | hr | hr | hr | hr
      · right
        left
        omega
      · right
        right
        omega
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hmodprev : (j - 1 + 2) % 7 = 1 := by omega
        rw [hf_eq (j - 1), hf_eq j, hr, hmodprev] at hlt
        norm_num at hlt
        omega
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hmodprev : (j - 1 + 2) % 7 = 2 := by omega
        rw [hf_eq (j - 1), hf_eq j, hr, hmodprev] at hlt
        norm_num at hlt
        omega
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hmodprev : (j - 1 + 2) % 7 = 3 := by omega
        rw [hf_eq (j - 1), hf_eq j, hr, hmodprev] at hlt
        norm_num at hlt
        omega
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hmodprev : (j - 1 + 2) % 7 = 4 := by omega
        rw [hf_eq (j - 1), hf_eq j, hr, hmodprev] at hlt
        norm_num at hlt
        omega
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hmodprev : (j - 1 + 2) % 7 = 5 := by omega
        rw [hf_eq (j - 1), hf_eq j, hr, hmodprev] at hlt
        norm_num at hlt
        omega
    · intro hdis
      rcases hdis with rfl | hj | hj
      · intro l hl
        exfalso
        omega
      · intro l hl
        have hrj : (j + 2) % 7 = 0 := by omega
        have hql : (l + 2) / 7 < (j + 2) / 7 := by omega
        have hql_int : (((l + 2) / 7 : ℕ) : ℤ) < (((j + 2) / 7 : ℕ) : ℤ) := by exact_mod_cast hql
        have hle := hf_le l
        rw [hf_mod0 j hrj]
        omega
      · intro l hl
        have hrj : (j + 2) % 7 = 1 := by omega
        have hfj := hf_mod1 j hrj
        by_cases hqlt : (l + 2) / 7 < (j + 2) / 7
        · have hql_int : (((l + 2) / 7 : ℕ) : ℤ) < (((j + 2) / 7 : ℕ) : ℤ) := by exact_mod_cast hqlt
          have hle := hf_le l
          rw [hfj]
          omega
        · have hqeq : (l + 2) / 7 = (j + 2) / 7 := by omega
          have hrl : (l + 2) % 7 = 0 := by omega
          have hfl := hf_mod0 l hrl
          rw [hfj, hfl, hqeq]
          omega
  have hfun : (fun j => ∀ l < j, P7526033917775806500.f1 l < P7526033917775806500.f1 j) = (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) := by
    funext j
    exact propext (hrec_iff j)
  have stepT : ∀ m c, Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) m = c → (m = 0 ∨ m % 7 = 5 ∨ m % 7 = 6) → Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (m + 1) = c + 1 := by
    intro m c hc hm
    rw [Nat.count_succ, hc, if_pos hm]
  have stepF : ∀ m c, Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) m = c → ¬ (m = 0 ∨ m % 7 = 5 ∨ m % 7 = 6) → Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (m + 1) = c := by
    intro m c hc hm
    rw [Nat.count_succ, hc, if_neg hm, add_zero]
  have hc0 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 0 = 0 := by simp
  have hc5 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 5 = 1 := by
    have h1 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 1 = 1 := stepT 0 0 hc0 (Or.inl rfl)
    have h2 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 2 = 1 := stepF 1 1 h1 (by omega)
    have h3 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 3 = 1 := stepF 2 1 h2 (by omega)
    have h4 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 4 = 1 := stepF 3 1 h3 (by omega)
    have h5 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 5 = 1 := stepF 4 1 h4 (by omega)
    exact h5
  have hc6 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) 6 = 2 := stepT 5 1 hc5 (Or.inr (Or.inl (by omega)))
  have hcount_pair : ∀ q, Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 5) = 2 * q + 1 ∧ Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 6) = 2 * q + 2 := by
    intro q
    induction q with
    | zero => exact ⟨by simpa using hc5, by simpa using hc6⟩
    | succ q ih =>
      obtain ⟨ihA, ihB⟩ := ih
      have s1 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 7) = 2 * q + 3 := by
        have h := stepT (7 * q + 6) (2 * q + 2) ihB (Or.inr (Or.inr (by omega)))
        rw [show 7 * q + 6 + 1 = 7 * q + 7 by ring] at h
        omega
      have s2 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 8) = 2 * q + 3 := by
        have h := stepF (7 * q + 7) (2 * q + 3) s1 (by omega)
        rw [show 7 * q + 7 + 1 = 7 * q + 8 by ring] at h
        exact h
      have s3 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 9) = 2 * q + 3 := by
        have h := stepF (7 * q + 8) (2 * q + 3) s2 (by omega)
        rw [show 7 * q + 8 + 1 = 7 * q + 9 by ring] at h
        exact h
      have s4 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 10) = 2 * q + 3 := by
        have h := stepF (7 * q + 9) (2 * q + 3) s3 (by omega)
        rw [show 7 * q + 9 + 1 = 7 * q + 10 by ring] at h
        exact h
      have s5 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 11) = 2 * q + 3 := by
        have h := stepF (7 * q + 10) (2 * q + 3) s4 (by omega)
        rw [show 7 * q + 10 + 1 = 7 * q + 11 by ring] at h
        exact h
      have s6 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 12) = 2 * q + 3 := by
        have h := stepF (7 * q + 11) (2 * q + 3) s5 (by omega)
        rw [show 7 * q + 11 + 1 = 7 * q + 12 by ring] at h
        exact h
      have hAnext : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (q + 1) + 5) = 2 * (q + 1) + 1 := by
        rw [show 7 * (q + 1) + 5 = 7 * q + 12 by ring, s6]
        ring
      have s7 : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 13) = 2 * q + 4 := by
        have h := stepT (7 * q + 12) (2 * q + 3) s6 (Or.inr (Or.inl (by omega)))
        rw [show 7 * q + 12 + 1 = 7 * q + 13 by ring] at h
        omega
      have hBnext : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * (q + 1) + 6) = 2 * (q + 1) + 2 := by
        rw [show 7 * (q + 1) + 6 = 7 * q + 13 by ring, s7]
        ring
      exact ⟨hAnext, hBnext⟩
  have nth_of_count : ∀ {idx t : ℕ}, (t = 0 ∨ t % 7 = 5 ∨ t % 7 = 6) → Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) t = idx → Nat.nth (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) idx = t := by
    intro idx t ht hc
    have h1 : Nat.nth (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) t) = t := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hd1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hd2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have hd3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hn1 : ([0, 6, 1] : List ℤ).getD 1 0 = 6 := by decide
  have hn2 : ([0, 6, 1] : List ℤ).getD 2 0 = 1 := by decide
  have hg0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hg1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
    have h := SequenceMachineLib.ogf_apply [0, 6, 1] [1, -1, -1, 1] 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd1, hn1, hg0, mul_zero, sub_zero] at h
    linarith
  have hg2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
    have h := SequenceMachineLib.ogf_apply [0, 6, 1] [1, -1, -1, 1] 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd2, hd1, hn2, hg0, hg1, mul_zero, zero_mul, add_zero] at h
    linarith
  have hB0 : P12690124925231980011.a 0 = 0 := by
    simp only [P12690124925231980011.a, SequenceMachineLib.memo_apply]
    exact hg0
  have hB1 : P12690124925231980011.a 1 = 6 := by
    simp only [P12690124925231980011.a, SequenceMachineLib.memo_apply]
    exact hg1
  have hB2 : P12690124925231980011.a 2 = 7 := by
    simp only [P12690124925231980011.a, SequenceMachineLib.memo_apply]
    exact hg2
  have hBrec_ogf : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] n = SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 6, 1] [1, -1, -1, 1] n (by show (3 : ℕ) ≤ n; exact hn) (by show (4 : ℕ) ≤ n + 1; omega)
    have hlen : ([1, -1, -1, 1] : List ℤ).length = 4 := by decide
    simp only [hlen, Finset.sum_range_succ, Finset.sum_range_zero, hd1, hd2, hd3, add_zero] at h
    linarith
  have hBrec : ∀ n, 3 ≤ n → P12690124925231980011.a n = P12690124925231980011.a (n - 1) + P12690124925231980011.a (n - 2) - P12690124925231980011.a (n - 3) := by
    intro n hn
    simp only [P12690124925231980011.a, SequenceMachineLib.memo_apply]
    exact hBrec_ogf n hn
  have hBtriple : ∀ q, (P12690124925231980011.a (2 * q) = if q = 0 then 0 else 7 * (q : ℤ)) ∧ P12690124925231980011.a (2 * q + 1) = 7 * (q : ℤ) + 6 ∧ P12690124925231980011.a (2 * q + 2) = 7 * (q : ℤ) + 7 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hB0
      · simpa using hB1
      · simpa using hB2
    | succ q ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hB3 : P12690124925231980011.a (2 * q + 3) = 7 * (q : ℤ) + 13 := by
        have hr := hBrec (2 * q + 3) (by omega)
        have e1 : 2 * q + 3 - 1 = 2 * q + 2 := by omega
        have e2 : 2 * q + 3 - 2 = 2 * q + 1 := by omega
        have e3 : 2 * q + 3 - 3 = 2 * q := by omega
        rw [e1, e2, e3, ih2, ih1, ih0] at hr
        rw [hr]
        by_cases hq : q = 0
        · rw [if_pos hq]
          subst hq
          norm_num
        · rw [if_neg hq]
          push_cast
          ring
      have hB4 : P12690124925231980011.a (2 * q + 4) = 7 * (q : ℤ) + 14 := by
        have hr := hBrec (2 * q + 4) (by omega)
        have e1 : 2 * q + 4 - 1 = 2 * q + 3 := by omega
        have e2 : 2 * q + 4 - 2 = 2 * q + 2 := by omega
        have e3 : 2 * q + 4 - 3 = 2 * q + 1 := by omega
        rw [e1, e2, e3, hB3, ih2, ih1] at hr
        rw [hr]
        push_cast
        ring
      refine ⟨?_, ?_, ?_⟩
      · have hidx : 2 * (q + 1) = 2 * q + 2 := by ring
        rw [hidx, ih2, if_neg (by omega)]
        push_cast
        ring
      · have hidx : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
        rw [hidx, hB3]
        push_cast
        ring
      · have hidx : 2 * (q + 1) + 2 = 2 * q + 4 := by ring
        rw [hidx, hB4]
        push_cast
        ring
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    have ht : Nat.nth (fun j => ∀ l < j, P7526033917775806500.f1 l < P7526033917775806500.f1 j) 0 = 0 := by
      rw [hfun]
      exact nth_of_count (Or.inl rfl) hc0
    have hL : P7526033917775806500.a 0 = 0 := by
      simp only [P7526033917775806500.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ht]
      rw [hf_eq 0]
      norm_num
    have hR : A047335 (0 + 1) = 0 := by
      simpa [A047335] using hB0
    rw [hL, hR]
  · have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hnpar | hnpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 2 := ⟨n / 2 - 1, by omega⟩
      have htQ : 7 * q + 6 = 0 ∨ (7 * q + 6) % 7 = 5 ∨ (7 * q + 6) % 7 = 6 := by
        right
        right
        omega
      have hcnt : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 6) = 2 * q + 2 := (hcount_pair q).2
      have ht : Nat.nth (fun j => ∀ l < j, P7526033917775806500.f1 l < P7526033917775806500.f1 j) (2 * q + 2) = 7 * q + 6 := by
        rw [hfun]
        exact nth_of_count htQ hcnt
      have hL : P7526033917775806500.a (2 * q + 2) = 7 * (q : ℤ) + 7 := by
        simp only [P7526033917775806500.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ht]
        exact hf6 q
      have hR : A047335 (2 * q + 2 + 1) = 7 * (q : ℤ) + 7 := by
        have hidx : A047335 (2 * q + 2 + 1) = P12690124925231980011.a (2 * q + 2) := by
          simp only [A047335]
          congr 1
        rw [hidx]
        exact (hBtriple q).2.2
      rw [hL, hR]
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
      have htQ : 7 * q + 5 = 0 ∨ (7 * q + 5) % 7 = 5 ∨ (7 * q + 5) % 7 = 6 := by
        right
        left
        omega
      have hcnt : Nat.count (fun j => j = 0 ∨ j % 7 = 5 ∨ j % 7 = 6) (7 * q + 5) = 2 * q + 1 := (hcount_pair q).1
      have ht : Nat.nth (fun j => ∀ l < j, P7526033917775806500.f1 l < P7526033917775806500.f1 j) (2 * q + 1) = 7 * q + 5 := by
        rw [hfun]
        exact nth_of_count htQ hcnt
      have hL : P7526033917775806500.a (2 * q + 1) = 7 * (q : ℤ) + 6 := by
        simp only [P7526033917775806500.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ht]
        exact hf5 q
      have hR : A047335 (2 * q + 1 + 1) = 7 * (q : ℤ) + 6 := by
        have hidx : A047335 (2 * q + 1 + 1) = P12690124925231980011.a (2 * q + 1) := by
          simp only [A047335]
          congr 1
        rw [hidx]
        exact (hBtriple q).2.1
      rw [hL, hR]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[record[lcm(3, n)]-(n+1)]` -/
theorem A047316.P9121934249884682227.correct : A047316.P9121934249884682227.Spec := by
  classical
  intro n
  have hf2 : ∀ j, P9121934249884682227.f2 j = Nat.lcm 3 j := by
    intro j
    simp [P9121934249884682227.f2]
  have hlcm_dvd : ∀ j : ℕ, 3 ∣ j → Nat.lcm 3 j = j := by
    intro j hj
    exact Nat.dvd_antisymm (Nat.lcm_dvd hj dvd_rfl) (Nat.dvd_lcm_right 3 j)
  have hlcm_not : ∀ j : ℕ, ¬ 3 ∣ j → Nat.lcm 3 j = 3 * j := by
    intro j hj
    have hgcd_dvd : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
    have hgcd_cases : Nat.gcd 3 j = 1 ∨ Nat.gcd 3 j = 3 :=
      (Nat.dvd_prime Nat.prime_three).mp hgcd_dvd
    have hgcd1 : Nat.gcd 3 j = 1 := by
      rcases hgcd_cases with h | h
      · exact h
      · exfalso
        apply hj
        rw [← h]
        exact Nat.gcd_dvd_right 3 j
    have hmul := Nat.gcd_mul_lcm 3 j
    rw [hgcd1] at hmul
    omega
  have hub : ∀ l : ℕ, Nat.lcm 3 l ≤ 3 * l := by
    intro l
    by_cases h : 3 ∣ l
    · rw [hlcm_dvd l h]
      omega
    · rw [hlcm_not l h]
  have hfrec_iff : ∀ j : ℕ, (∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) ↔ j = 0 ∨ j % 3 ≠ 0 := by
    intro j
    constructor
    · intro hj
      by_contra hcon
      push_neg at hcon
      obtain ⟨hj0, hjmod⟩ := hcon
      have hlt := hj (j - 1) (by omega)
      rw [hf2 (j - 1), hf2 j, hlcm_not (j - 1) (by omega), hlcm_dvd j (by omega)] at hlt
      omega
    · intro hj l hl
      rcases hj with rfl | hjmod
      · omega
      · rw [hf2 l, hf2 j, hlcm_not j (by omega)]
        have hubl := hub l
        omega
  have hcount_rec : ∀ m : ℕ, Nat.count (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) m = m - (m - 1) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m = 0 ∨ m % 3 ≠ 0
      · have hp : ∀ l < m, P9121934249884682227.f2 l < P9121934249884682227.f2 m := (hfrec_iff m).mpr hm
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ l < m, P9121934249884682227.f2 l < P9121934249884682227.f2 m) := fun h => hm ((hfrec_iff m).mp h)
        rw [if_neg hp]
        push_neg at hm
        omega
  have hr_rec : ∀ n : ℕ, Nat.nth (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) n = n + (n - 1) / 2 := by
    intro n
    have hp_g : ∀ l < n + (n - 1) / 2, P9121934249884682227.f2 l < P9121934249884682227.f2 (n + (n - 1) / 2) := (hfrec_iff _).mpr (by omega)
    have hcount_g : Nat.count (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) (n + (n - 1) / 2) = n := by
      rw [hcount_rec]
      omega
    have h := Nat.nth_count (p := fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) hp_g
    rw [hcount_g] at h
    exact h
  have hf1_eq : ∀ n : ℕ, P9121934249884682227.f1 n = (P9121934249884682227.f2 (Nat.nth (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) n) : ℤ) - (n + 1 : ℤ) := by
    intro n
    simp only [P9121934249884682227.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hf1_zero : P9121934249884682227.f1 0 = -1 := by
    rw [hf1_eq]
    have hrn : Nat.nth (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) 0 = 0 := by
      have h := hr_rec 0
      omega
    rw [hrn, hf2 0, hlcm_dvd 0 (by norm_num)]
    norm_num
  have hf1_odd : ∀ k : ℕ, P9121934249884682227.f1 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    rw [hf1_eq]
    have hrn : Nat.nth (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) (2 * k + 1) = 3 * k + 1 := by
      have h := hr_rec (2 * k + 1)
      omega
    rw [hrn, hf2, hlcm_not (3 * k + 1) (by omega)]
    push_cast
    ring
  have hf1_even : ∀ k : ℕ, P9121934249884682227.f1 (2 * k + 2) = 7 * (k : ℤ) + 3 := by
    intro k
    rw [hf1_eq]
    have hrn : Nat.nth (fun j : ℕ => ∀ l < j, P9121934249884682227.f2 l < P9121934249884682227.f2 j) (2 * k + 2) = 3 * k + 2 := by
      have h := hr_rec (2 * k + 2)
      omega
    rw [hrn, hf2, hlcm_not (3 * k + 2) (by omega)]
    push_cast
    ring
  have hiff_a : ∀ x : ℕ, (∀ j : ℕ, P9121934249884682227.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hf1_odd (x / 7)]
        omega
      · intro hmod
        apply hx (2 * (x / 7) + 2)
        rw [hf1_even (x / 7)]
        omega
    · intro hx j hj
      by_cases hj0 : j = 0
      · subst hj0
        rw [hf1_zero] at hj
        omega
      · rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hj_eq : j = 2 * k' + 2 := by omega
          rw [hj_eq, hf1_even] at hj
          apply hx.2
          omega
        · rw [hk, hf1_odd] at hj
          apply hx.1
          omega
  have hcount_a : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j : ℕ, P9121934249884682227.f1 j ≠ (x : ℤ)) m = m - ((m + 5) / 7 + (m + 3) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 1 ∨ m % 7 = 3
      · have hp : ¬ (∀ j : ℕ, P9121934249884682227.f1 j ≠ (m : ℤ)) := by
          intro h
          have h2 := (hiff_a m).mp h
          omega
        rw [if_neg hp]
        omega
      · push_neg at hm
        have hp : ∀ j : ℕ, P9121934249884682227.f1 j ≠ (m : ℤ) := (hiff_a m).mpr hm
        rw [if_pos hp]
        omega
  have ha_of : ∀ m n : ℕ, (∀ j : ℕ, P9121934249884682227.f1 j ≠ (m : ℤ)) → Nat.count (fun x : ℕ => ∀ j : ℕ, P9121934249884682227.f1 j ≠ (x : ℤ)) m = n → P9121934249884682227.a n = m := by
    intro m n hp hcount
    have hnth : Nat.nth (fun x : ℕ => ∀ j : ℕ, P9121934249884682227.f1 j ≠ (x : ℤ)) n = m := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ, P9121934249884682227.f1 j ≠ (x : ℤ)) hp
      rw [hcount] at h
      exact h
    simp only [P9121934249884682227.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have ha_cases : ∀ q : ℕ, P9121934249884682227.a (5 * q) = 7 * q ∧ P9121934249884682227.a (5 * q + 1) = 7 * q + 2 ∧ P9121934249884682227.a (5 * q + 2) = 7 * q + 4 ∧ P9121934249884682227.a (5 * q + 3) = 7 * q + 5 ∧ P9121934249884682227.a (5 * q + 4) = 7 * q + 6 := by
    intro q
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply ha_of
      · apply (hiff_a _).mpr
        constructor <;> omega
      · rw [hcount_a]
        omega
    · apply ha_of
      · apply (hiff_a _).mpr
        constructor <;> omega
      · rw [hcount_a]
        omega
    · apply ha_of
      · apply (hiff_a _).mpr
        constructor <;> omega
      · rw [hcount_a]
        omega
    · apply ha_of
      · apply (hiff_a _).mpr
        constructor <;> omega
      · rw [hcount_a]
        omega
    · apply ha_of
      · apply (hiff_a _).mpr
        constructor <;> omega
      · rw [hcount_a]
        omega
  have hb0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    norm_num
  have hb1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hrec_b : ∀ n : ℕ, 6 ≤ n → SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
    rw [h]; simp [Finset.sum_range_succ]; ring
  have hb6 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 6 = 9 := by
    rw [hrec_b 6 (by norm_num)]
    norm_num [hb0, hb1, hb5]
  have hb7 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 7 = 11 := by
    rw [hrec_b 7 (by norm_num)]
    norm_num [hb1, hb2, hb6]
  have hb8 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 8 = 12 := by
    rw [hrec_b 8 (by norm_num)]
    norm_num [hb2, hb3, hb7]
  have hb9 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 9 = 13 := by
    rw [hrec_b 9 (by norm_num)]
    norm_num [hb3, hb4, hb8]
  have hb_blocks : ∀ q : ℕ, (SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q) = 7 * (q : ℤ) ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q + 1) = 7 * (q : ℤ) + 2 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q + 2) = 7 * (q : ℤ) + 4 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q + 3) = 7 * (q : ℤ) + 5 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * q + 4) = 7 * (q : ℤ) + 6) ∧ (SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 1)) = 7 * ((q + 1 : ℕ) : ℤ) ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 1) + 1) = 7 * ((q + 1 : ℕ) : ℤ) + 2 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 1) + 2) = 7 * ((q + 1 : ℕ) : ℤ) + 4 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 1) + 3) = 7 * ((q + 1 : ℕ) : ℤ) + 5 ∧ SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 1) + 4) = 7 * ((q + 1 : ℕ) : ℤ) + 6) := by
    intro q
    induction q with
    | zero =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
    | succ q ih =>
      obtain ⟨⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩⟩ := ih
      have c0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 2)) = 7 * ((q + 2 : ℕ) : ℤ) := by
        rw [hrec_b (5 * (q + 2)) (by omega)]
        have e1 : 5 * (q + 2) - 1 = 5 * (q + 1) + 4 := by omega
        have e2 : 5 * (q + 2) - 5 = 5 * (q + 1) := by omega
        have e3 : 5 * (q + 2) - 6 = 5 * q + 4 := by omega
        rw [e1, e2, e3, b4, b0, a4]
        push_cast
        ring
      have c1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 2) + 1) = 7 * ((q + 2 : ℕ) : ℤ) + 2 := by
        rw [hrec_b (5 * (q + 2) + 1) (by omega)]
        have e1 : 5 * (q + 2) + 1 - 1 = 5 * (q + 2) := by omega
        have e2 : 5 * (q + 2) + 1 - 5 = 5 * (q + 1) + 1 := by omega
        have e3 : 5 * (q + 2) + 1 - 6 = 5 * (q + 1) := by omega
        rw [e1, e2, e3, c0, b1, b0]
        push_cast
        ring
      have c2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 2) + 2) = 7 * ((q + 2 : ℕ) : ℤ) + 4 := by
        rw [hrec_b (5 * (q + 2) + 2) (by omega)]
        have e1 : 5 * (q + 2) + 2 - 1 = 5 * (q + 2) + 1 := by omega
        have e2 : 5 * (q + 2) + 2 - 5 = 5 * (q + 1) + 2 := by omega
        have e3 : 5 * (q + 2) + 2 - 6 = 5 * (q + 1) + 1 := by omega
        rw [e1, e2, e3, c1, b2, b1]
        push_cast
        ring
      have c3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 2) + 3) = 7 * ((q + 2 : ℕ) : ℤ) + 5 := by
        rw [hrec_b (5 * (q + 2) + 3) (by omega)]
        have e1 : 5 * (q + 2) + 3 - 1 = 5 * (q + 2) + 2 := by omega
        have e2 : 5 * (q + 2) + 3 - 5 = 5 * (q + 1) + 3 := by omega
        have e3 : 5 * (q + 2) + 3 - 6 = 5 * (q + 1) + 2 := by omega
        rw [e1, e2, e3, c2, b3, b2]
        push_cast
        ring
      have c4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (5 * (q + 2) + 4) = 7 * ((q + 2 : ℕ) : ℤ) + 6 := by
        rw [hrec_b (5 * (q + 2) + 4) (by omega)]
        have e1 : 5 * (q + 2) + 4 - 1 = 5 * (q + 2) + 3 := by omega
        have e2 : 5 * (q + 2) + 4 - 5 = 5 * (q + 1) + 4 := by omega
        have e3 : 5 * (q + 2) + 4 - 6 = 5 * (q + 1) + 3 := by omega
        rw [e1, e2, e3, c3, b4, b3]
        push_cast
        ring
      exact ⟨⟨b0, b1, b2, b3, b4⟩, ⟨c0, c1, c2, c3, c4⟩⟩
  have hRHS : ∀ m : ℕ, A047316 (m + 1) = SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m := by
    intro m
    rfl
  have hmod_cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod_cases with hm | hm | hm | hm | hm
  · obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q := ⟨n / 5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha_cases q
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hb_blocks q).1
    rw [hRHS, a0, b0]; push_cast; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q + 1 := ⟨n / 5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha_cases q
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hb_blocks q).1
    rw [hRHS, a1, b1]; push_cast; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q + 2 := ⟨n / 5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha_cases q
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hb_blocks q).1
    rw [hRHS, a2, b2]; push_cast; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q + 3 := ⟨n / 5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha_cases q
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hb_blocks q).1
    rw [hRHS, a3, b3]; push_cast; ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 5 * q + 4 := ⟨n / 5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := ha_cases q
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hb_blocks q).1
    rw [hRHS, a4, b4]; push_cast; ring

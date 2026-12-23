import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047338(2*(n+1))]` -/
theorem A047330.P5927557405571157454.correct : A047330.P5927557405571157454.Spec := by
  classical
  set p : ℕ → Prop := fun x => ∀ j, A047330.P5927557405571157454.f1 j ≠ (x : ℤ) with hp_def
  set c : ℕ → ℕ := fun n => 7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) with hc_def
  have hc_apply : ∀ n, c n = 7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else if n % 5 = 2 then 3 else if n % 5 = 3 then 5 else 6) := fun n => rfl
  have hf_even : ∀ k : ℕ, A047330.P5927557405571157454.f1 (2 * k) = 7 * (k : ℤ) + 2 := by
    intro k
    have hsub : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
    have hfloor : ⌊(((4 * k + 1 : ℕ)) : ℚ) / 4⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    simp only [A047330.P5927557405571157454.f1, SequenceMachineLib.memo_apply, A047338, A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply]
    rw [hsub, hfloor]
    push_cast
    ring
  have hf_odd : ∀ k : ℕ, A047330.P5927557405571157454.f1 (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    have hsub : 2 * (2 * k + 1 + 1) - 1 = 4 * k + 3 := by omega
    have hfloor : ⌊(((4 * k + 3 : ℕ)) : ℚ) / 4⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      have hk : (0 : ℚ) ≤ (k : ℚ) := by positivity
      constructor <;> linarith
    simp only [A047330.P5927557405571157454.f1, SequenceMachineLib.memo_apply, A047338, A047338.P6849355561173755493.a, SequenceMachineLib.memo_apply]
    rw [hsub, hfloor]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, p x ↔ x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      have hx2 : ∀ j, A047330.P5927557405571157454.f1 j ≠ (x : ℤ) := hx
      have h2 : x % 7 ≠ 2 := by
        intro hmod
        have h := hx2 (2 * (x / 7))
        rw [hf_even] at h
        apply h
        have hxe : x = 7 * (x / 7) + x % 7 := by omega
        rw [hmod] at hxe
        omega
      have h4 : x % 7 ≠ 4 := by
        intro hmod
        have h := hx2 (2 * (x / 7) + 1)
        rw [hf_odd] at h
        apply h
        have hxe : x = 7 * (x / 7) + x % 7 := by omega
        rw [hmod] at hxe
        omega
      omega
    · intro hx
      show ∀ j, A047330.P5927557405571157454.f1 j ≠ (x : ℤ)
      intro j heq
      obtain ⟨k, hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      rcases hk with hk | hk
      · rw [hk, hf_even] at heq
        have hx7 : x % 7 = 2 := by omega
        omega
      · rw [hk, hf_odd] at heq
        have hx7 : x % 7 = 4 := by omega
        omega
  have hp_c : ∀ n, p (c n) := by
    intro n
    rw [hp_iff]
    simp only [hc_apply]
    split_ifs <;> omega
  have hc5 : ∀ n, c (n + 5) = c n + 7 := by
    intro n
    simp only [hc_apply]
    split_ifs <;> omega
  have hc_lt : ∀ n, c n < c (n + 1) := by
    intro n
    simp only [hc_apply]
    split_ifs <;> omega
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ hc_lt
  have hc_inj : Function.Injective c := hc_strict.injective
  have hinf : {x | p x}.Infinite := by
    first
      | exact Set.infinite_of_injective_forall_mem hc_inj (fun n => hp_c n)
      | exact Set.Infinite.mono (fun y hy => by obtain ⟨n, rfl⟩ := hy; exact hp_c n) (Set.infinite_range_of_injective hc_inj)
  have hcount7 : ∀ m, Nat.count p (m + 7) = Nat.count p m + 5 := by
    intro m
    have h7 : (∑ i ∈ Finset.range 7, if p (m + i) then (1 : ℕ) else 0) = 5 := by
      have e1 : (m + 1) % 7 = (m % 7 + 1) % 7 := by omega
      have e2 : (m + 2) % 7 = (m % 7 + 2) % 7 := by omega
      have e3 : (m + 3) % 7 = (m % 7 + 3) % 7 := by omega
      have e4 : (m + 4) % 7 = (m % 7 + 4) % 7 := by omega
      have e5 : (m + 5) % 7 = (m % 7 + 5) % 7 := by omega
      have e6 : (m + 6) % 7 = (m % 7 + 6) % 7 := by omega
      have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp_iff, add_zero] <;> rw [e1, e2, e3, e4, e5, e6, h] <;> norm_num
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter, Finset.sum_range_add, h7]
  have hcount_q : ∀ m, Nat.count p m = Nat.count (fun x => x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 5 ∨ x % 7 = 6) m := by
    intro m
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact hp_iff x
  have hcount_c_aux : ∀ k r, r < 5 → Nat.count p (c (5 * k + r)) = 5 * k + r := by
    intro k
    induction k with
    | zero =>
      intro r hr
      interval_cases r <;> rw [hcount_q] <;> simp only [hc_apply] <;> decide
    | succ k IH =>
      intro r hr
      have harg : 5 * (k + 1) + r = (5 * k + r) + 5 := by ring
      rw [harg, hc5, hcount7]
      have hIH := IH r hr
      omega
  have hcount_c : ∀ n, Nat.count p (c n) = n := by
    intro n
    have hdecomp : 5 * (n / 5) + n % 5 = n := by omega
    have h := hcount_c_aux (n / 5) (n % 5) (by omega)
    rw [hdecomp] at h
    exact h
  have gn0 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 0 0 = 0 := by decide
  have gn1 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 1 0 = 1 := by decide
  have gn2 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 2 0 = 2 := by decide
  have gn3 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 3 0 = 2 := by decide
  have gn4 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have gn5 : ([0, 1, 2, 2, 1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have gd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have gd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have gd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have gd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have gd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by simp [SequenceMachineLib.ogf_zero, gn0]
  have hb1 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, gn1, gd1]
  have hb2 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, gn2, gd1, gd2]
  have hb3 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, gn3, gd1, gd2, gd3]
  have hb4 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, gn4, gd1, gd2, gd3, gd4]
  have hb5 : SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4, gn5, gd1, gd2, gd3, gd4, gd5]
  have hrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
    simp [Finset.sum_range_succ, gd1, gd2, gd3, gd4, gd5, gd6] at h
    linear_combination h
  have hb_c : ∀ n, SequenceMachineLib.ogf [0, 1, 2, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = ((c n : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 6
    · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5, hc_apply]
    · have hn6 : 6 ≤ n := by omega
      rw [hrec n hn6, IH (n - 1) (by omega), IH (n - 5) (by omega), IH (n - 6) (by omega)]
      have e1 : c (n - 1) = c (n - 6) + 7 := by
        have hh := hc5 (n - 6)
        have he : n - 6 + 5 = n - 1 := by omega
        rw [he] at hh
        exact hh
      have e2 : c n = c (n - 5) + 7 := by
        have hh := hc5 (n - 5)
        have he : n - 5 + 5 = n := by omega
        rw [he] at hh
        exact hh
      rw [e1, e2]
      push_cast
      ring
  intro n
  have hnth_a : A047330.P5927557405571157454.a n = c n := by
    simp only [A047330.P5927557405571157454.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, ← hp_def]
    have h2 : Nat.nth p (Nat.count p (c n)) = c n := by
      first
        | exact Nat.nth_count (hp_c n)
        | exact Nat.nth_count hinf (hp_c n)
    rw [hcount_c n] at h2
    exact h2
  rw [hnth_a]
  have hsub : n + 1 - 1 = n := by omega
  simp only [A047330, A047330.P14598785486968771483.a, SequenceMachineLib.memo_apply, hsub]
  exact (hb_c n).symm

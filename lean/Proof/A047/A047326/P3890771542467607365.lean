import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047374(n+1)-1]` -/
theorem A047326.P3890771542467607365.correct : A047326.P3890771542467607365.Spec := by
  classical
  have gd374n0 : ([4, 1, 2] : List ℤ).getD 0 0 = 4 := by decide
  have gd374n1 : ([4, 1, 2] : List ℤ).getD 1 0 = 1 := by decide
  have gd374n2 : ([4, 1, 2] : List ℤ).getD 2 0 = 2 := by decide
  have gd374d1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd374d2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have gd374d3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have gd326n0 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 0 0 = 0 := by decide
  have gd326n1 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 1 0 = 1 := by decide
  have gd326n2 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 2 0 = 1 := by decide
  have gd326n3 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 3 0 = 3 := by decide
  have gd326n4 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 4 0 = 1 := by decide
  have gd326n5 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 5 0 = 1 := by decide
  have gd326d1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd326d2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have gd326d3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have gd326d4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have gd326d5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have gd326d6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have h3740 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 0 = 4 := by
    rw [SequenceMachineLib.ogf_zero]
    exact gd374n0
  have h3741 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd374n1, gd374d1, h3740]
  have h3742 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 2 = 11 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd374n2, gd374d1, gd374d2, h3740, h3741]
  have h3260 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    exact gd326n0
  have h3261 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd326n1, gd326d1, h3260]
  have h3262 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd326n2, gd326d1, gd326d2, h3260, h3261]
  have h3263 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd326n3, gd326d1, gd326d2, gd326d3, h3260, h3261, h3262]
  have h3264 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd326n4, gd326d1, gd326d2, gd326d3, gd326d4, h3260, h3261, h3262, h3263]
  have h3265 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, gd326n5, gd326d1, gd326d2, gd326d3, gd326d4, gd326d5, h3260, h3261, h3262, h3263, h3264]
  have h374rec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] n = SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [4, 1, 2] [1, -1, -1, 1] n (by show 3 ≤ n; omega) (by show 4 ≤ n + 1; omega)
    norm_num [Finset.sum_range_succ, gd374d1, gd374d2, gd374d3] at h
    omega
  have h326rec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; omega) (by show 7 ≤ n + 1; omega)
    norm_num [Finset.sum_range_succ, gd326d1, gd326d2, gd326d3, gd326d4, gd326d5, gd326d6] at h
    omega
  have h374 : ∀ n, SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] n = ((7 * (n / 2) + 4 + n % 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [h3740, h3741, h3742]
      · have hn3 : 3 ≤ n := by omega
        rw [h374rec n hn3, ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega)]
        push_cast
        omega
  have h326 : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 2 else 0) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> norm_num [h3260, h3261, h3262, h3263, h3264, h3265]
      · have hn6 : 6 ≤ n := by omega
        rw [h326rec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        push_cast
        split_ifs <;> omega
  have hf1 : ∀ j, A047326.P3890771542467607365.f1 j = ((7 * (j / 2) + 3 + j % 2 : ℕ) : ℤ) := by
    intro j
    have hj : A047326.P3890771542467607365.f1 j = SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] j - 1 := by
      simp [A047326.P3890771542467607365.f1, A047374, A047374.P4917687810506494208.a]
    rw [hj, h374 j]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, (∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 4 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 7))
        rw [hf1]
        have e1 : (2 * (x / 7)) / 2 = x / 7 := by omega
        have e2 : (2 * (x / 7)) % 2 = 0 := by omega
        have hnat : 7 * (x / 7) + 3 + 0 = x := by omega
        rw [e1, e2, hnat]
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hf1]
        have e1 : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have e2 : (2 * (x / 7) + 1) % 2 = 1 := by omega
        have hnat : 7 * (x / 7) + 3 + 1 = x := by omega
        rw [e1, e2, hnat]
    · intro hx j heq
      obtain ⟨hx1, hx2⟩ := hx
      rw [hf1] at heq
      have hnat : 7 * (j / 2) + 3 + j % 2 = x := by
        exact_mod_cast heq
      have hjlt : j % 2 < 2 := Nat.mod_lt j (by norm_num)
      omega
  have hcount : ∀ m, Nat.count (fun x => ∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)) m = 5 * (m / 7) + m % 7 - (if 4 ≤ m % 7 then 1 else 0) - (if 5 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m % 7 = 3 ∨ m % 7 = 4
      · have hpm : ¬ (∀ j, A047326.P3890771542467607365.f1 j ≠ (m : ℤ)) := by
          rw [hp_iff]
          omega
        rw [Nat.count_succ, ih, if_neg hpm]
        split_ifs <;> omega
      · have hpm : ∀ j, A047326.P3890771542467607365.f1 j ≠ (m : ℤ) := by
          rw [hp_iff]
          omega
        rw [Nat.count_succ, ih, if_pos hpm]
        split_ifs <;> omega
  have huniq : ∀ (n x : ℕ), (∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)) → Nat.count (fun x => ∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)) x = n → x = 7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 2 else 0) := by
    intro n x hx hc
    rw [hcount x] at hc
    rw [hp_iff x] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
    have hnlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    split_ifs at hc ⊢ <;> omega
  have hinj : Function.Injective (fun k : ℕ => 7 * k) := by
    intro a b hab
    have hab' : 7 * a = 7 * b := hab
    omega
  have hrange : (Set.range (fun k : ℕ => 7 * k)).Infinite := Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun k : ℕ => 7 * k) ⊆ {x : ℕ | ∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)} := by
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    simp only [Set.mem_setOf_eq]
    rw [hp_iff]
    have hmod7 : (7 * k) % 7 = 0 := by omega
    omega
  have hinf : {x : ℕ | ∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)}.Infinite := by
    intro hfin
    exact hrange (hfin.subset hsub)
  intro n
  have hnth_mem := Nat.nth_mem_of_infinite hinf n
  have hnth_count := Nat.count_nth_of_infinite hinf n
  have hnth_eq := huniq n _ hnth_mem hnth_count
  have ha : A047326.P3890771542467607365.a n = Nat.nth (fun x => ∀ j, A047326.P3890771542467607365.f1 j ≠ (x : ℤ)) n := by
    simp [A047326.P3890771542467607365.a, SequenceMachineLib.nth_eq]
  have hRHS : A047326 (n + 1) = ((7 * (n / 5) + n % 5 + (if 3 ≤ n % 5 then 2 else 0) : ℕ) : ℤ) := by
    have h1 : A047326 (n + 1) = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
      simp [A047326, A047326.P10885686397017012037.a]
    rw [h1]
    exact h326 n
  rw [ha, hnth_eq]
  exact hRHS.symm

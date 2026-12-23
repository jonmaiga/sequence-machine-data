import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047362(n+1), A017053(n)]` -/
theorem A047305.P9255368083607896368.correct : A047305.P9255368083607896368.Spec := by
  intro n
  classical
  have hfloor : ∀ j : ℕ, ⌊(j : ℚ) / 4⌋ = ((j / 4 : ℕ) : ℤ) := by
    intro j
    rw [Int.floor_eq_iff]
    have hj_eq : (j : ℚ) = ((j % 4 : ℕ) : ℚ) + 4 * ((j / 4 : ℕ) : ℚ) := by
      have h := (Nat.mod_add_div j 4).symm
      exact_mod_cast h
    have hr0 : (0 : ℚ) ≤ ((j % 4 : ℕ) : ℚ) := by positivity
    have hr4 : ((j % 4 : ℕ) : ℚ) < 4 := by
      have h := Nat.mod_lt j (by norm_num : 0 < 4)
      exact_mod_cast h
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hf1 : ∀ j : ℕ, P9255368083607896368.f1 j = ((j + 2 + 3 * (j / 4) : ℕ) : ℤ) := by
    intro j
    have hj : j + 1 - 1 = j := by omega
    simp only [P9255368083607896368.f1, SequenceMachineLib.memo_apply, A047362,
      A047362.P986576239208204357.a, hj]
    rw [hfloor j]
    push_cast
    ring
  have hf2 : ∀ j : ℕ, P9255368083607896368.f2 j = ((7 * j + 6 : ℕ) : ℤ) := by
    intro j
    simp only [P9255368083607896368.f2, SequenceMachineLib.memo_apply, A017053,
      A017053.P7458143650627556555.a, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, ((∃ j, P9255368083607896368.f1 j = (x : ℤ)) ∨
      ∃ j, P9255368083607896368.f2 j = (x : ℤ)) ↔ 2 ≤ x % 7 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hx : x = j + 2 + 3 * (j / 4) := by exact_mod_cast hj.symm
        omega
      · rw [hf2 j] at hj
        have hx : x = 7 * j + 6 := by exact_mod_cast hj.symm
        omega
    · intro hx2
      by_cases h6 : x % 7 = 6
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        have hx : x = 7 * (x / 7) + 6 := by omega
        exact_mod_cast hx.symm
      · left
        refine ⟨4 * (x / 7) + (x % 7 - 2), ?_⟩
        rw [hf1]
        have hx : x = 7 * (x / 7) + x % 7 := by omega
        have hjdiv : (4 * (x / 7) + (x % 7 - 2)) / 4 = x / 7 := by omega
        have hnat : (4 * (x / 7) + (x % 7 - 2)) + 2 +
            3 * ((4 * (x / 7) + (x % 7 - 2)) / 4) = x := by omega
        exact_mod_cast hnat
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ =>
      (∃ j, P9255368083607896368.f1 j = (x : ℤ)) ∨
        ∃ j, P9255368083607896368.f2 j = (x : ℤ)) m =
      5 * (m / 7) + (if 2 < m % 7 then m % 7 - 2 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hpm : 2 ≤ m % 7
      · have hp : (∃ j, P9255368083607896368.f1 j = (m : ℤ)) ∨
            ∃ j, P9255368083607896368.f2 j = (m : ℤ) := (hp_iff m).mpr hpm
        rw [if_pos hp]
        split_ifs <;> omega
      · have hnp : ¬ ((∃ j, P9255368083607896368.f1 j = (m : ℤ)) ∨
            ∃ j, P9255368083607896368.f2 j = (m : ℤ)) := by
          intro h
          have h2 := (hp_iff m).mp h
          omega
        rw [if_neg hnp]
        split_ifs <;> omega
  have hFmod : ∀ k : ℕ, (7 * (k / 5) + k % 5 + 2) % 7 = k % 5 + 2 := by
    intro k
    omega
  have hFdiv : ∀ k : ℕ, (7 * (k / 5) + k % 5 + 2) / 7 = k / 5 := by
    intro k
    omega
  have hpF : (∃ j, P9255368083607896368.f1 j =
      ((7 * (n / 5) + n % 5 + 2 : ℕ) : ℤ)) ∨
      ∃ j, P9255368083607896368.f2 j = ((7 * (n / 5) + n % 5 + 2 : ℕ) : ℤ) := by
    rw [hp_iff (7 * (n / 5) + n % 5 + 2), hFmod n]
    have hn5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num : 0 < 5)
    omega
  have hcountF : Nat.count (fun x : ℕ =>
      (∃ j, P9255368083607896368.f1 j = (x : ℤ)) ∨
        ∃ j, P9255368083607896368.f2 j = (x : ℤ)) (7 * (n / 5) + n % 5 + 2) = n := by
    rw [hcount, hFdiv n, hFmod n]
    split_ifs <;> omega
  have hogf : ∀ k : ℕ, SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
      [1, -1, 0, 0, 0, -1, 1] k = ((7 * (k / 5) + k % 5 + 2 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · have h0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_zero]
          decide
        have h1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]
          decide
        have h2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]
          decide
        have h3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
          decide
        have h4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
          decide
        have h5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
          rw [SequenceMachineLib.ogf_apply]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4]
          decide
        interval_cases k <;>
          simp only [h0, h1, h2, h3, h4, h5] <;> norm_num
      · have hk6 : 6 ≤ k := by omega
        have hlag := SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] k (by show 6 ≤ k; omega) (by show 7 ≤ k + 1; omega)
        norm_num [Finset.sum_range_succ] at hlag
        rw [hlag, ih (k - 1) (by omega), ih (k - 5) (by omega), ih (k - 6) (by omega)]
        have hnat : (7 * (k / 5) + k % 5 + 2) +
            (7 * ((k - 6) / 5) + (k - 6) % 5 + 2) =
            (7 * ((k - 1) / 5) + (k - 1) % 5 + 2) +
            (7 * ((k - 5) / 5) + (k - 5) % 5 + 2) := by omega
        have hnatZ : ((7 * (k / 5) + k % 5 + 2 : ℕ) : ℤ) +
            ((7 * ((k - 6) / 5) + (k - 6) % 5 + 2 : ℕ) : ℤ) =
            ((7 * ((k - 1) / 5) + (k - 1) % 5 + 2 : ℕ) : ℤ) +
            ((7 * ((k - 5) / 5) + (k - 5) % 5 + 2 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        omega
  have hnth_aux : Nat.nth (fun x : ℕ =>
      (∃ j, P9255368083607896368.f1 j = (x : ℤ)) ∨
        ∃ j, P9255368083607896368.f2 j = (x : ℤ))
      (Nat.count (fun x : ℕ =>
        (∃ j, P9255368083607896368.f1 j = (x : ℤ)) ∨
          ∃ j, P9255368083607896368.f2 j = (x : ℤ)) (7 * (n / 5) + n % 5 + 2)) =
      7 * (n / 5) + n % 5 + 2 := by
    apply Nat.nth_count
    exact hpF
  rw [hcountF] at hnth_aux
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P9255368083607896368.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047305, hn1,
    P12762120673703858608.a, SequenceMachineLib.memo_apply]
  rw [hnth_aux]
  exact (hogf n).symm

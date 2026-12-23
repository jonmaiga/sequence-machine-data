import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[filter[2*n+1, #%3]]` -/
theorem A047248.P5678138680501915008.correct : A047248.P5678138680501915008.Spec := by
  classical
  intro n
  have hf2 : ∀ j, P5678138680501915008.f2 j = 2 * j + 1 := by
    intro j
    simp [P5678138680501915008.f2]
  have hiff2 : ∀ j, (P5678138680501915008.f2 j % 3 = 1) ↔ j % 3 = 0 := by
    intro j
    rw [hf2 j]
    omega
  have hcount2 : ∀ m, Nat.count (fun j => P5678138680501915008.f2 j % 3 = 1) m = (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 3 = 0
      · have hp : P5678138680501915008.f2 m % 3 = 1 := (hiff2 m).mpr hm
        rw [if_pos hp]
        omega
      · have hp : ¬ P5678138680501915008.f2 m % 3 = 1 := by
          rw [hf2 m]
          omega
        rw [if_neg hp]
        omega
  have hnth2 : ∀ k, Nat.nth (fun j => P5678138680501915008.f2 j % 3 = 1) k = 3 * k := by
    intro k
    have hp_g : P5678138680501915008.f2 (3 * k) % 3 = 1 := (hiff2 (3 * k)).mpr (by omega)
    have hcount_g : Nat.count (fun j => P5678138680501915008.f2 j % 3 = 1) (3 * k) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun j => P5678138680501915008.f2 j % 3 = 1) hp_g
    rw [hcount_g] at h
    exact h
  have hf1 : ∀ j, P5678138680501915008.f1 j = 6 * j + 1 := by
    intro j
    have h1 : P5678138680501915008.f1 j =
        P5678138680501915008.f2 (Nat.nth (fun j => P5678138680501915008.f2 j % 3 = 1) j) := by
      simp [P5678138680501915008.f1, SequenceMachineLib.nth_eq]
    rw [h1, hnth2 j, hf2]
    omega
  have hiff : ∀ x : ℕ, (∀ j, P5678138680501915008.f1 j ≠ x) ↔ x % 6 ≠ 1 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x / 6)
      rw [hf1]
      omega
    · intro hx j hj
      rw [hf1] at hj
      omega
  have hcounta : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5678138680501915008.f1 j ≠ x) m = m - (m + 4) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 1
      · have hp : ¬ (∀ j, P5678138680501915008.f1 j ≠ m) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5678138680501915008.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have ha_form : ∀ n, P5678138680501915008.a n = n + (n + 4) / 5 := by
    intro n
    have hgmod : (n + (n + 4) / 5) % 6 ≠ 1 := by omega
    have hgcount : Nat.count (fun x : ℕ => ∀ j, P5678138680501915008.f1 j ≠ x)
        (n + (n + 4) / 5) = n := by
      rw [hcounta]
      omega
    have hp_g : ∀ j, P5678138680501915008.f1 j ≠ (n + (n + 4) / 5) :=
      (hiff _).mpr hgmod
    have hnth : Nat.nth (fun x : ℕ => ∀ j, P5678138680501915008.f1 j ≠ x) n =
        n + (n + 4) / 5 := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5678138680501915008.f1 j ≠ x) hp_g
      rw [hgcount] at h
      exact h
    simp only [P5678138680501915008.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hB : ∀ k, A047248.P18055925771588462977.a k =
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k := by
    intro k
    simp [A047248.P18055925771588462977.a]
  have ho0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have ho1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0]
  have ho2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1]
  have ho3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2]
  have ho4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3]
  have ho5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3, ho4]
  have hinit : ∀ n, n < 6 -> (P5678138680501915008.a n : ℤ) = A047248.P18055925771588462977.a n := by
    intro n hn
    interval_cases n <;> simp [ha_form, hB, ho0, ho1, ho2, ho3, ho4, ho5]
  have harec_nat : ∀ n, 6 ≤ n -> P5678138680501915008.a n + P5678138680501915008.a (n - 6) =
      P5678138680501915008.a (n - 1) + P5678138680501915008.a (n - 5) := by
    intro n hn
    rw [ha_form n, ha_form (n - 1), ha_form (n - 5), ha_form (n - 6)]
    omega
  have harec : ∀ n, 6 ≤ n -> (P5678138680501915008.a n : ℤ) =
      (P5678138680501915008.a (n - 1) : ℤ) + (P5678138680501915008.a (n - 5) : ℤ) -
      (P5678138680501915008.a (n - 6) : ℤ) := by
    intro n hn
    have hnat := harec_nat n hn
    have hcast : (P5678138680501915008.a n : ℤ) + (P5678138680501915008.a (n - 6) : ℤ) =
        (P5678138680501915008.a (n - 1) : ℤ) + (P5678138680501915008.a (n - 5) : ℤ) := by
      exact_mod_cast hnat
    omega
  have hBrec : ∀ n, 6 ≤ n -> A047248.P18055925771588462977.a n =
      A047248.P18055925771588462977.a (n - 1) + A047248.P18055925771588462977.a (n - 5) -
      A047248.P18055925771588462977.a (n - 6) := by
    intro n hn
    have hlen1 : ([0, 2, 1, 1, 1, 1] : List ℤ).length ≤ n := by
      show 6 ≤ n
      exact hn
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    rw [hB n, h]
    simp [Finset.sum_range_succ, ← hB] <;> ring
  have hmain : ∀ n, (P5678138680501915008.a n : ℤ) = A047248.P18055925771588462977.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 6
    · exact hinit n hn
    · have hn6 : 6 ≤ n := by omega
      rw [harec n hn6, hBrec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
  have hRHS : A047248 (n + 1) = A047248.P18055925771588462977.a n := by
    simp [A047248]
  rw [hRHS]
  exact hmain n

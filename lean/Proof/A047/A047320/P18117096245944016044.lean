import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047335(n+1), A017041(n)]` -/
theorem A047320.P18117096245944016044.correct : A047320.P18117096245944016044.Spec := by
  intro n
  classical
  have hrecB : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] n = SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 6, 1] [1, -1, -1, 1] n (by simp; omega) (by simp; omega)
    rw [h]
    simp [Finset.sum_range_succ, List.getD]; ring
  have hB : ∀ n, SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] n = 7 * ((n / 2 : ℕ) : ℤ) + 6 * ((n % 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · have hb0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
          simp [SequenceMachineLib.ogf_zero, List.getD]
        have hb1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
          rw [SequenceMachineLib.ogf_apply]
          simp [Finset.sum_range_succ, List.getD, hb0]
        have hb2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
          rw [SequenceMachineLib.ogf_apply]
          simp [Finset.sum_range_succ, List.getD, hb0, hb1]
        interval_cases n <;> simp [hb0, hb1, hb2]
      · have hn3' : 3 ≤ n := by omega
        rw [hrecB n hn3', ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega)]
        omega
  have hrecC : ∀ n, 4 ≤ n → A047320.P2280778315708017815.a n = A047320.P2280778315708017815.a (n - 1) + A047320.P2280778315708017815.a (n - 3) - A047320.P2280778315708017815.a (n - 4) := by
    intro n hn
    have hle : ([0, 5, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    simp only [A047320.P2280778315708017815.a]
    rw [h]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have hC : ∀ n, A047320.P2280778315708017815.a n = 7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 0 then (0 : ℤ) else if n % 3 = 1 then 5 else 6) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [A047320.P2280778315708017815.a, SequenceMachineLib.rec_of_lt]
      · have hn4' : 4 ≤ n := by omega
        rw [hrecC n hn4', ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hm3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hm3 with hm | hm | hm
        · have e1 : (n - 1) % 3 = 2 := by omega
          have e3 : (n - 3) % 3 = 0 := by omega
          have e4 : (n - 4) % 3 = 2 := by omega
          simp [hm, e1, e3, e4]; omega
        · have e1 : (n - 1) % 3 = 0 := by omega
          have e3 : (n - 3) % 3 = 1 := by omega
          have e4 : (n - 4) % 3 = 0 := by omega
          simp [hm, e1, e3, e4]; omega
        · have e1 : (n - 1) % 3 = 1 := by omega
          have e3 : (n - 3) % 3 = 2 := by omega
          have e4 : (n - 4) % 3 = 1 := by omega
          simp [hm, e1, e3, e4]; omega
  have hf1 : ∀ j : ℕ, P18117096245944016044.f1 j = 7 * ((j / 2 : ℕ) : ℤ) + 6 * ((j % 2 : ℕ) : ℤ) := by
    intro j
    have hj := hB j
    simp only [P18117096245944016044.f1, A047335, A047335.P12690124925231980011.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    exact hj
  have hf2 : ∀ j : ℕ, P18117096245944016044.f2 j = 7 * (j : ℤ) + 5 := by
    intro j
    simp only [P18117096245944016044.f2, A017041, A017041.P2403978402019689245.a, SequenceMachineLib.memo_apply]
    push_cast; ring
  have hpred : ∀ x : ℕ, ((∃ j, P18117096245944016044.f1 j = (x : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (x : ℤ)) ↔ x % 7 = 0 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hjN : 7 * (j / 2) + 6 * (j % 2) = x := by exact_mod_cast hj
        have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hpar with hp | hp <;> omega
      · rw [hf2 j] at hj
        have hjN : 7 * j + 5 = x := by exact_mod_cast hj
        omega
    · intro hx
      rcases hx with h0 | h0 | h0
      · left
        refine ⟨2 * (x / 7), ?_⟩
        rw [hf1]
        have e1 : (2 * (x / 7)) / 2 = x / 7 := by omega
        have e2 : (2 * (x / 7)) % 2 = 0 := by omega
        rw [e1, e2]
        exact_mod_cast (show 7 * (x / 7) + 6 * 0 = x by omega)
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        exact_mod_cast (show 7 * (x / 7) + 5 = x by omega)
      · left
        refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf1]
        have e1 : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have e2 : (2 * (x / 7) + 1) % 2 = 1 := by omega
        rw [e1, e2]
        exact_mod_cast (show 7 * (x / 7) + 6 * 1 = x by omega)
  have hcount : ∀ y : ℕ, Nat.count (fun x : ℕ => (∃ j, P18117096245944016044.f1 j = (x : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (x : ℤ)) y = 3 * (y / 7) + (if y % 7 = 0 then 0 else if y % 7 = 6 then 2 else 1) := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
      simp only [Nat.count_succ, ih]
      by_cases hp : (∃ j, P18117096245944016044.f1 j = (y : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (y : ℤ)
      · rw [if_pos hp]
        have hres := (hpred y).mp hp
        split_ifs <;> omega
      · rw [if_neg hp]
        have hres : ¬ (y % 7 = 0 ∨ y % 7 = 5 ∨ y % 7 = 6) := fun h => hp ((hpred y).mpr h)
        split_ifs <;> omega
  have hpm : (∃ j, P18117096245944016044.f1 j = ((7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 5 else 6) : ℕ) : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = ((7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 5 else 6) : ℕ) : ℤ) := by
    apply (hpred _).mpr
    split_ifs <;> omega
  have hcountm : Nat.count (fun x : ℕ => (∃ j, P18117096245944016044.f1 j = (x : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (x : ℤ)) (7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 5 else 6)) = n := by
    rw [hcount]
    split_ifs <;> omega
  have hnth : Nat.nth (fun x : ℕ => (∃ j, P18117096245944016044.f1 j = (x : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (x : ℤ)) n = 7 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 5 else 6) := by
    have hnt := Nat.nth_count (p := fun x : ℕ => (∃ j, P18117096245944016044.f1 j = (x : ℤ)) ∨ ∃ j, P18117096245944016044.f2 j = (x : ℤ)) hpm
    rw [hcountm] at hnt
    exact hnt
  have hRHS : A047320 (n + 1) = A047320.P2280778315708017815.a n := by
    simp only [A047320, Nat.add_sub_cancel]
  simp only [P18117096245944016044.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth, hRHS, hC n]
  split_ifs <;> push_cast <;> omega

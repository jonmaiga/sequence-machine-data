import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047319(n+1), A047335(n+1)]` -/
theorem A047320.P15930961433998153022.correct : A047320.P15930961433998153022.Spec := by
  intro n
  classical
  have hogf_rec : ∀ (num : List ℤ) (m : ℕ), num.length ≤ 3 → 3 ≤ m →
      SequenceMachineLib.ogf num [1, -1, -1, 1] m =
        SequenceMachineLib.ogf num [1, -1, -1, 1] (m - 1) +
          SequenceMachineLib.ogf num [1, -1, -1, 1] (m - 2) -
            SequenceMachineLib.ogf num [1, -1, -1, 1] (m - 3) := by
    intro num m hnum hm
    have h := SequenceMachineLib.ogf_eq_lags num [1, -1, -1, 1] m (by omega)
      (by show (4 : ℕ) ≤ m + 1; omega)
    rw [h]; simp [Finset.sum_range_succ]; ring
  have ho1_0 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 0 = 5 := by
    rw [SequenceMachineLib.ogf_zero]; norm_num
  have ho1_1 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho1_0]
  have ho1_2 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 2 = 12 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho1_0, ho1_1]
  have ho1_3 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 3 = 13 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho1_0, ho1_1, ho1_2]
  have ho2_0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]; norm_num
  have ho2_1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho2_0]
  have ho2_2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho2_0, ho2_1]
  have ho2_3 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 3 = 13 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho2_0, ho2_1, ho2_2]
  have hO1 : ∀ k : ℕ,
      SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (2 * k) = ((7 * k + 5 : ℕ) : ℤ) ∧
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (2 * k + 1) =
          ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk0 : k = 0
    · subst hk0
      constructor <;> norm_num [ho1_0, ho1_1]
    by_cases hk1 : k = 1
    · subst hk1
      constructor <;> norm_num [ho1_2, ho1_3]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have ih1 := ih (m + 1) (by omega)
    have ih0 := ih m (by omega)
    have heven : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (2 * (m + 2)) =
        ((7 * (m + 2) + 5 : ℕ) : ℤ) := by
      have hr := hogf_rec [5, 1, 1] (2 * (m + 2)) (by decide) (by omega)
      rw [show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 2) - 2 = 2 * (m + 1) by omega,
        show 2 * (m + 2) - 3 = 2 * m + 1 by omega, ih1.2, ih1.1, ih0.2] at hr
      rw [hr]; push_cast; ring
    have hodd : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (2 * (m + 2) + 1) =
        ((7 * (m + 2) + 6 : ℕ) : ℤ) := by
      have hr := hogf_rec [5, 1, 1] (2 * (m + 2) + 1) (by decide) (by omega)
      rw [show 2 * (m + 2) + 1 - 1 = 2 * (m + 2) by omega,
        show 2 * (m + 2) + 1 - 2 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 2) + 1 - 3 = 2 * (m + 1) by omega, heven, ih1.2, ih1.1] at hr
      rw [hr]; push_cast; ring
    exact ⟨heven, hodd⟩
  have hO2 : ∀ k : ℕ,
      SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (2 * k) = ((7 * k : ℕ) : ℤ) ∧
        SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (2 * k + 1) =
          ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk0 : k = 0
    · subst hk0
      constructor <;> norm_num [ho2_0, ho2_1]
    by_cases hk1 : k = 1
    · subst hk1
      constructor <;> norm_num [ho2_2, ho2_3]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have ih1 := ih (m + 1) (by omega)
    have ih0 := ih m (by omega)
    have heven : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (2 * (m + 2)) =
        ((7 * (m + 2) : ℕ) : ℤ) := by
      have hr := hogf_rec [0, 6, 1] (2 * (m + 2)) (by decide) (by omega)
      rw [show 2 * (m + 2) - 1 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 2) - 2 = 2 * (m + 1) by omega,
        show 2 * (m + 2) - 3 = 2 * m + 1 by omega, ih1.2, ih1.1, ih0.2] at hr
      rw [hr]; push_cast; ring
    have hodd : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (2 * (m + 2) + 1) =
        ((7 * (m + 2) + 6 : ℕ) : ℤ) := by
      have hr := hogf_rec [0, 6, 1] (2 * (m + 2) + 1) (by decide) (by omega)
      rw [show 2 * (m + 2) + 1 - 1 = 2 * (m + 2) by omega,
        show 2 * (m + 2) + 1 - 2 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 2) + 1 - 3 = 2 * (m + 1) by omega, heven, ih1.2, ih1.1] at hr
      rw [hr]; push_cast; ring
    exact ⟨heven, hodd⟩
  have hR0 : P2280778315708017815.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P2280778315708017815.a] using h
  have hR1 : P2280778315708017815.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P2280778315708017815.a] using h
  have hR2 : P2280778315708017815.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P2280778315708017815.a] using h
  have hR3 : P2280778315708017815.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P2280778315708017815.a] using h
  have hR_rec : ∀ n : ℕ, 4 ≤ n →
      P2280778315708017815.a n =
        P2280778315708017815.a (n - 1) + P2280778315708017815.a (n - 3) -
          P2280778315708017815.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n)
      (by show (4 : ℕ) ≤ n; omega)
    simp only [P2280778315708017815.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hR4 : P2280778315708017815.a 4 = 12 := by
    rw [hR_rec 4 (by omega)]; norm_num [hR3, hR1, hR0]
  have hR5 : P2280778315708017815.a 5 = 13 := by
    rw [hR_rec 5 (by omega)]; norm_num [hR4, hR2, hR1]
  have hRform : ∀ k : ℕ,
      P2280778315708017815.a (3 * k) = ((7 * k : ℕ) : ℤ) ∧
        P2280778315708017815.a (3 * k + 1) = ((7 * k + 5 : ℕ) : ℤ) ∧
          P2280778315708017815.a (3 * k + 2) = ((7 * k + 6 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [hR0, hR1, hR2]
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [hR3, hR4, hR5]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have ih1 := ih (m + 1) (by omega)
    have ih0 := ih m (by omega)
    have hA : P2280778315708017815.a (3 * (m + 2)) = ((7 * (m + 2) : ℕ) : ℤ) := by
      have hr := hR_rec (3 * (m + 2)) (by omega)
      rw [show 3 * (m + 2) - 1 = 3 * (m + 1) + 2 by omega,
        show 3 * (m + 2) - 3 = 3 * (m + 1) by omega,
        show 3 * (m + 2) - 4 = 3 * m + 2 by omega, ih1.2.2, ih1.1, ih0.2.2] at hr
      rw [hr]; push_cast; ring
    have hB : P2280778315708017815.a (3 * (m + 2) + 1) =
        ((7 * (m + 2) + 5 : ℕ) : ℤ) := by
      have hr := hR_rec (3 * (m + 2) + 1) (by omega)
      rw [show 3 * (m + 2) + 1 - 1 = 3 * (m + 2) by omega,
        show 3 * (m + 2) + 1 - 3 = 3 * (m + 1) + 1 by omega,
        show 3 * (m + 2) + 1 - 4 = 3 * (m + 1) by omega, hA, ih1.2.1, ih1.1] at hr
      rw [hr]; push_cast; ring
    have hC : P2280778315708017815.a (3 * (m + 2) + 2) =
        ((7 * (m + 2) + 6 : ℕ) : ℤ) := by
      have hr := hR_rec (3 * (m + 2) + 2) (by omega)
      rw [show 3 * (m + 2) + 2 - 1 = 3 * (m + 2) + 1 by omega,
        show 3 * (m + 2) + 2 - 3 = 3 * (m + 1) + 2 by omega,
        show 3 * (m + 2) + 2 - 4 = 3 * (m + 1) + 1 by omega, hB, ih1.2.2, ih1.2.1] at hr
      rw [hr]; push_cast; ring
    exact ⟨hA, hB, hC⟩
  have hf1 : ∀ j : ℕ, P15930961433998153022.f1 j =
      SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] j := by
    intro j
    simp [P15930961433998153022.f1, A047319,
      A047319.P1316057527686454446.a]
  have hf2 : ∀ j : ℕ, P15930961433998153022.f2 j =
      SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] j := by
    intro j
    simp [P15930961433998153022.f2, A047335,
      A047335.P12690124925231980011.a]
  have hpchar : ∀ x : ℕ,
      ((∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
        ∃ j, P15930961433998153022.f2 j = (x : ℤ)) ↔
        x % 7 = 0 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1] at hj
        rcases (show j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 by omega) with hjk | hjk
        · rw [hjk, (hO1 (j / 2)).1] at hj
          have hnat : 7 * (j / 2) + 5 = x := by exact_mod_cast hj
          right; left; omega
        · rw [hjk, (hO1 (j / 2)).2] at hj
          have hnat : 7 * (j / 2) + 6 = x := by exact_mod_cast hj
          right; right; omega
      · rw [hf2] at hj
        rcases (show j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 by omega) with hjk | hjk
        · rw [hjk, (hO2 (j / 2)).1] at hj
          have hnat : 7 * (j / 2) = x := by exact_mod_cast hj
          left; omega
        · rw [hjk, (hO2 (j / 2)).2] at hj
          have hnat : 7 * (j / 2) + 6 = x := by exact_mod_cast hj
          right; right; omega
    · intro h
      rcases h with h | h | h
      · right
        refine ⟨2 * (x / 7), ?_⟩
        rw [hf2, (hO2 (x / 7)).1]
        have hxx : 7 * (x / 7) = x := by omega
        rw [hxx]
      · left
        refine ⟨2 * (x / 7), ?_⟩
        rw [hf1, (hO1 (x / 7)).1]
        have hxx : 7 * (x / 7) + 5 = x := by omega
        rw [hxx]
      · left
        refine ⟨2 * (x / 7) + 1, ?_⟩
        rw [hf1, (hO1 (x / 7)).2]
        have hxx : 7 * (x / 7) + 6 = x := by omega
        rw [hxx]
  have hcount_succ_mod : ∀ a : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (a + 1) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) a +
          (if a % 7 = 0 ∨ a % 7 = 5 ∨ a % 7 = 6 then 1 else 0) := by
    intro a
    rw [Nat.count_succ]
    by_cases ha : a % 7 = 0 ∨ a % 7 = 5 ∨ a % 7 = 6
    · rw [if_pos ha, if_pos ((hpchar a).mpr ha)]
    · rw [if_neg ha, if_neg (fun hh => ha ((hpchar a).mp hh))]
  have hstep1 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 1) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k) + 1 := by
    intro k
    have h := hcount_succ_mod (7 * k)
    simpa [show (7 * k) % 7 = 0 by omega] using h
  have hstep2 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 2) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 1) := by
    intro k
    have h := hcount_succ_mod (7 * k + 1)
    simpa [show ¬ ((7 * k + 1) % 7 = 0 ∨ (7 * k + 1) % 7 = 5 ∨
      (7 * k + 1) % 7 = 6) by omega] using h
  have hstep3 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 3) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 2) := by
    intro k
    have h := hcount_succ_mod (7 * k + 2)
    simpa [show ¬ ((7 * k + 2) % 7 = 0 ∨ (7 * k + 2) % 7 = 5 ∨
      (7 * k + 2) % 7 = 6) by omega] using h
  have hstep4 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 4) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 3) := by
    intro k
    have h := hcount_succ_mod (7 * k + 3)
    simpa [show ¬ ((7 * k + 3) % 7 = 0 ∨ (7 * k + 3) % 7 = 5 ∨
      (7 * k + 3) % 7 = 6) by omega] using h
  have hstep5 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 5) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 4) := by
    intro k
    have h := hcount_succ_mod (7 * k + 4)
    simpa [show ¬ ((7 * k + 4) % 7 = 0 ∨ (7 * k + 4) % 7 = 5 ∨
      (7 * k + 4) % 7 = 6) by omega] using h
  have hstep6 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 6) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 5) + 1 := by
    intro k
    have h := hcount_succ_mod (7 * k + 5)
    simpa [show (7 * k + 5) % 7 = 5 by omega] using h
  have hstep7 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 7) =
        Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 6) + 1 := by
    intro k
    have h := hcount_succ_mod (7 * k + 6)
    simpa [show (7 * k + 6) % 7 = 6 by omega] using h
  have hcount7 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 := hstep1 k
      have e2 := hstep2 k
      have e3 := hstep3 k
      have e4 := hstep4 k
      have e5 := hstep5 k
      have e6 := hstep6 k
      have e7 := hstep7 k
      have e : 7 * (k + 1) = 7 * k + 7 := by ring
      rw [e]
      omega
  have hcount5 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 5) = 3 * k + 1 := by
    intro k
    have e1 := hstep1 k
    have e2 := hstep2 k
    have e3 := hstep3 k
    have e4 := hstep4 k
    have e5 := hstep5 k
    have hc := hcount7 k
    omega
  have hcount6 : ∀ k : ℕ,
      Nat.count (fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨
          ∃ j, P15930961433998153022.f2 j = (x : ℤ)) (7 * k + 6) = 3 * k + 2 := by
    intro k
    have e6 := hstep6 k
    have hc := hcount5 k
    omega
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  rcases hk with rfl | rfl | rfl
  · have hp := (hpchar (7 * k)).mpr (Or.inl (show (7 * k) % 7 = 0 by omega))
    have ha : P15930961433998153022.a (3 * k) = 7 * k := by
      have hnth := Nat.nth_count (p := fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨ ∃ j, P15930961433998153022.f2 j = (x : ℤ)) hp
      rw [hcount7 k] at hnth
      simpa only [P15930961433998153022.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using hnth
    rw [ha]
    simp [A047320, (hRform k).1]
  · have hp := (hpchar (7 * k + 5)).mpr
      (Or.inr (Or.inl (show (7 * k + 5) % 7 = 5 by omega)))
    have ha : P15930961433998153022.a (3 * k + 1) = 7 * k + 5 := by
      have hnth := Nat.nth_count (p := fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨ ∃ j, P15930961433998153022.f2 j = (x : ℤ)) hp
      rw [hcount5 k] at hnth
      simpa only [P15930961433998153022.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using hnth
    rw [ha]
    simp [A047320, (hRform k).2.1]
  · have hp := (hpchar (7 * k + 6)).mpr
      (Or.inr (Or.inr (show (7 * k + 6) % 7 = 6 by omega)))
    have ha : P15930961433998153022.a (3 * k + 2) = 7 * k + 6 := by
      have hnth := Nat.nth_count (p := fun x => (∃ j, P15930961433998153022.f1 j = (x : ℤ)) ∨ ∃ j, P15930961433998153022.f2 j = (x : ℤ)) hp
      rw [hcount6 k] at hnth
      simpa only [P15930961433998153022.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq] using hnth
    rw [ha]
    simp [A047320, (hRform k).2.2]

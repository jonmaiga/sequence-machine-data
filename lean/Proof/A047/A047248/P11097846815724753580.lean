import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n+5, 6)]` -/
theorem A047248.P11097846815724753580.correct : A047248.P11097846815724753580.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j + 5) 6 = 0 ↔ ¬ 6 ∣ (j + 5) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _
        intro hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j : ℕ, P11097846815724753580.f1 j = P11097846815724753580.f2 j ↔ j % 6 ≠ 1 := by
    intro j
    have hvj := hv j
    simp only [P11097846815724753580.f1, P11097846815724753580.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hv0 : SequenceMachineLib.valuation (j + 5) 6 = 0 := h.symm
      have hd : ¬ 6 ∣ j + 5 := hvj.mp hv0
      intro hmod
      apply hd
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 5) 6 = 0 := by
        apply hvj.mpr
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      rw [hv0]
  have hp_b : ∀ n : ℕ, (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j)
      (n + (n + 4) / 5) := by
    intro n
    show P11097846815724753580.f1 (n + (n + 4) / 5) =
      P11097846815724753580.f2 (n + (n + 4) / 5)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j)
      (n + (n + 4) / 5) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 4) % 5 = 4
      · have hb : (n + 1) + ((n + 1) + 4) / 5 = (n + (n + 4) / 5) + 2 := by omega
        have hmid : ¬ (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j)
            ((n + (n + 4) / 5) + 1) := by
          show ¬ P11097846815724753580.f1 ((n + (n + 4) / 5) + 1) =
            P11097846815724753580.f2 ((n + (n + 4) / 5) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + (n + 4) / 5) + 2 = ((n + (n + 4) / 5) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + ((n + 1) + 4) / 5 = (n + (n + 4) / 5) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j) n =
      n + (n + 4) / 5 := by
    intro n
    have hnc : Nat.nth
        (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j)
        (Nat.count (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j)
          (n + (n + 4) / 5)) = n + (n + 4) / 5 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hogf : ∀ k : ℕ, SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] k =
      ((k + (k + 4) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
      have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
      have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
      have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
      have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
      have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
      have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
        simp [SequenceMachineLib.ogf_zero]
      have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
        rw [SequenceMachineLib.ogf_apply]
        simp [Finset.sum_range_succ, hb0]
      have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
        rw [SequenceMachineLib.ogf_apply]
        simp [Finset.sum_range_succ, hb0, hb1]
      have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
        rw [SequenceMachineLib.ogf_apply]
        simp [Finset.sum_range_succ, hb0, hb1, hb2]
      have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
        rw [SequenceMachineLib.ogf_apply]
        simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
      have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
        rw [SequenceMachineLib.ogf_apply]
        simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
      by_cases hk : k < 6
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hb5]
      · have hk6 : 6 ≤ k := by omega
        have hlen1 : ([0, 2, 1, 1, 1, 1] : List ℤ).length ≤ k := by
          simp
          omega
        have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ k + 1 := by
          simp
          omega
        have hlag := SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] k hlen1 hlen2
        have e1 := ih (k - 1) (by omega)
        have e2 := ih (k - 5) (by omega)
        have e3 := ih (k - 6) (by omega)
        have hlen_eq : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 6 := rfl
        have ha0 : (0 + 1 : ℕ) = 1 := rfl
        have ha1 : (1 + 1 : ℕ) = 2 := rfl
        have ha2 : (2 + 1 : ℕ) = 3 := rfl
        have ha3 : (3 + 1 : ℕ) = 4 := rfl
        have ha4 : (4 + 1 : ℕ) = 5 := rfl
        have ha5 : (5 + 1 : ℕ) = 6 := rfl
        rw [hlag, hlen_eq]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          ha0, ha1, ha2, ha3, ha4, ha5, hd1, hd2, hd3, hd4, hd5, hd6,
          zero_mul, one_mul, zero_add, add_zero]
        rw [e1, e2, e3]
        have hnat : (k - 1 + ((k - 1) + 4) / 5) + (k - 5 + ((k - 5) + 4) / 5) =
            (k + (k + 4) / 5) + (k - 6 + ((k - 6) + 4) / 5) := by omega
        have hZ : ((k - 1 + ((k - 1) + 4) / 5 : ℕ) : ℤ) +
            ((k - 5 + ((k - 5) + 4) / 5 : ℕ) : ℤ) =
            ((k + (k + 4) / 5 : ℕ) : ℤ) +
            ((k - 6 + ((k - 6) + 4) / 5 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        push_cast at hZ
        push_cast
        linarith
  intro n
  have ha : P11097846815724753580.a n = SequenceMachineLib.nth
      (fun j => P11097846815724753580.f1 j = P11097846815724753580.f2 j) n := by
    simp [P11097846815724753580.a]
  rw [ha, hnth n]
  have hRhs : A047248 (n + 1) =
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    simp [A047248, A047248.P18055925771588462977.a]
  rw [hRhs, hogf n]

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(n², 4%(n+3))]` -/
theorem A047216.P18382832786756416560.correct : A047216.P18382832786756416560.Spec := by
  have hB0 : A047216.P8081485729369326129.a 0 = 1 := by
    unfold A047216.P8081485729369326129.a
    have hlt : (0 : ℕ) < ([1] : List ℤ).length := by simp
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hBsucc : ∀ k : ℕ, A047216.P8081485729369326129.a (k + 1) =
      5 * (k : ℤ) + 3 - A047216.P8081485729369326129.a k := by
    intro k
    have hlen : ([1] : List ℤ).length ≤ k + 1 := by simp
    unfold A047216.P8081485729369326129.a
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have hlt : k < k + 1 := by omega
    simp only [Nat.add_sub_cancel, hlt, if_true]
    push_cast
    ring
  have hB1 : A047216.P8081485729369326129.a 1 = 2 := by
    have h := hBsucc 0
    rw [hB0] at h
    norm_num at h
    exact h
  have hf_odd : ∀ m : ℕ, P18382832786756416560.f1 (2 * m + 1) = 1 := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp only [P18382832786756416560.f1, SequenceMachineLib.memo_apply]
      decide
    · have hm1 : 1 ≤ m := by omega
      simp only [P18382832786756416560.f1, SequenceMachineLib.memo_apply]
      have hmod : 4 % (2 * m + 1 + 3) = 4 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hg_dvd4 : Nat.gcd ((2 * m + 1) ^ 2) 4 ∣ 4 := Nat.gcd_dvd_right _ _
      have hg_dvd_sq : Nat.gcd ((2 * m + 1) ^ 2) 4 ∣ (2 * m + 1) ^ 2 :=
        Nat.gcd_dvd_left _ _
      have hg_le : Nat.gcd ((2 * m + 1) ^ 2) 4 ≤ 4 :=
        Nat.le_of_dvd (by norm_num) hg_dvd4
      have hg_pos : 0 < Nat.gcd ((2 * m + 1) ^ 2) 4 := by
        by_contra hcon
        have hg0 : Nat.gcd ((2 * m + 1) ^ 2) 4 = 0 := by omega
        rw [hg0] at hg_dvd4
        simp at hg_dvd4
      have hodd_sq : (2 * m + 1) ^ 2 = 2 * (2 * m * m + 2 * m) + 1 := by ring
      have hg_cases : Nat.gcd ((2 * m + 1) ^ 2) 4 = 1 ∨
          Nat.gcd ((2 * m + 1) ^ 2) 4 = 2 ∨
          Nat.gcd ((2 * m + 1) ^ 2) 4 = 3 ∨
          Nat.gcd ((2 * m + 1) ^ 2) 4 = 4 := by omega
      rcases hg_cases with hg | hg | hg | hg
      · exact hg
      · rw [hg] at hg_dvd_sq
        obtain ⟨c, hc⟩ := hg_dvd_sq
        omega
      · rw [hg] at hg_dvd4
        exact absurd hg_dvd4 (by decide)
      · rw [hg] at hg_dvd_sq
        have h2dvd : 2 ∣ (2 * m + 1) ^ 2 := dvd_trans (by norm_num) hg_dvd_sq
        obtain ⟨c, hc⟩ := h2dvd
        omega
  have hf_even : ∀ m : ℕ, 1 ≤ m → P18382832786756416560.f1 (2 * m) = 4 := by
    intro m hm
    simp only [P18382832786756416560.f1, SequenceMachineLib.memo_apply]
    have hmod : 4 % (2 * m + 3) = 4 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hdiv : 4 ∣ (2 * m) ^ 2 := ⟨m * m, by ring⟩
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hdiv dvd_rfl)
  have hf_pair : ∀ k : ℕ, P18382832786756416560.f1 (k + 1) +
      P18382832786756416560.f1 (k + 1 + 1) = 5 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨m, rfl⟩ := hk
      have h1 : m + m + 1 = 2 * m + 1 := by ring
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h1, h2, hf_odd m, hf_even (m + 1) (by omega)]
    · obtain ⟨m, rfl⟩ := hk
      have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h1, hf_even (m + 1) (by omega), hf_odd (m + 1)]
  have hAstep : ∀ j : ℕ, (P18382832786756416560.a (j + 1) : ℤ) =
      (P18382832786756416560.a j : ℤ) + (P18382832786756416560.f1 (j + 1) : ℤ) := by
    intro j
    simp only [P18382832786756416560.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P18382832786756416560.a 0 = 1 := by
    simp [P18382832786756416560.a, P18382832786756416560.f1, Finset.sum_range_succ]
  have ha1 : P18382832786756416560.a 1 = 2 := by
    simp [P18382832786756416560.a, P18382832786756416560.f1, Finset.sum_range_succ]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp only [A047216, Nat.add_sub_cancel]
      rw [ha0, hB0]
      norm_num
    · by_cases hn1 : n = 1
      · subst hn1
        simp only [A047216, Nat.add_sub_cancel]
        rw [ha1, hB1]
        norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
        have ihk := ih k (by omega)
        simp only [A047216, Nat.add_sub_cancel] at ihk ⊢
        have hA2 : (P18382832786756416560.a (k + 1 + 1) : ℤ) =
            (P18382832786756416560.a k : ℤ) + 5 := by
          rw [hAstep (k + 1), hAstep k]
          have hf2 : (P18382832786756416560.f1 (k + 1) : ℤ) +
              (P18382832786756416560.f1 (k + 1 + 1) : ℤ) = 5 := by
            exact_mod_cast hf_pair k
          omega
        have hB2 : A047216.P8081485729369326129.a (k + 1 + 1) =
            A047216.P8081485729369326129.a k + 5 := by
          rw [hBsucc (k + 1), hBsucc k]
          push_cast
          ring
        rw [hA2, ihk, hB2]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=1, a(5)=1` -/
theorem A047326.P2059291866887242269.correct : A047326.P2059291866887242269.Spec := by
  have hf0 : P2059291866887242269.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 0) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf1 : P2059291866887242269.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 1) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf2 : P2059291866887242269.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 2) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf3 : P2059291866887242269.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 3) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf4 : P2059291866887242269.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 4) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf5 : P2059291866887242269.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := 5) (by decide)
    simpa [P2059291866887242269.f1] using h
  have hf : ∀ n : ℕ, 1 ≤ n → P2059291866887242269.f1 n = if n % 5 = 3 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn1
      by_cases hn6 : 6 ≤ n
      · have hrecf : P2059291866887242269.f1 n = P2059291866887242269.f1 (n - 5) ^ P2059291866887242269.f1 (n - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 3, 1, 1] (fun n f1 => f1 (n - 5) ^ f1 (n - 1)) (n := n) (by show 6 ≤ n; exact hn6)
          have h5lt : n - 5 < n := by omega
          have h1lt : n - 1 < n := by omega
          simpa [P2059291866887242269.f1, h5lt, h1lt] using h
        rw [hrecf, IH (n - 5) (by omega) (by omega), IH (n - 1) (by omega) (by omega)]
        by_cases h3 : n % 5 = 3
        · have h5m : (n - 5) % 5 = 3 := by omega
          have h1m : (n - 1) % 5 ≠ 3 := by omega
          simp [h3, h5m, h1m]
        · have h5m : (n - 5) % 5 ≠ 3 := by omega
          simp [h3, h5m]
      · have hnlt : n < 6 := by omega
        interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
  have hperiod : ∀ n : ℕ, 6 ≤ n → P2059291866887242269.f1 n = P2059291866887242269.f1 (n - 5) := by
    intro n hn
    rw [hf n (by omega), hf (n - 5) (by omega)]
    have hm : (n - 5) % 5 = n % 5 := by omega
    rw [hm]
  have hb0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have hb1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0]
    decide
  have hb2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1]
    decide
  have hb3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2]
    decide
  have hb4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3]
    decide
  have hb5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb0, hb1, hb2, hb3, hb4]
    decide
  have hbrec : ∀ n : ℕ, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hnum : ([0, 1, 1, 3, 1, 1] : List ℤ).length ≤ n := by
      show 6 ≤ n
      exact hn
    have hden : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
    have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
    have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
    have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
    have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
    have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hnum hden
    simp [Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] at h
    linarith [h]
  have hmain : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P2059291866887242269.f1 j) : ℤ) = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn6 : 6 ≤ n
      · have IH1 := IH (n - 1) (by omega)
        have IH5 := IH (n - 5) (by omega)
        have IH6 := IH (n - 6) (by omega)
        have e1 : (n - 1) + 1 = n := by omega
        rw [e1] at IH1
        have hSn : ((∑ j ∈ Finset.range (n + 1), P2059291866887242269.f1 j) : ℤ) = ((∑ j ∈ Finset.range n, P2059291866887242269.f1 j) : ℤ) + (P2059291866887242269.f1 n : ℤ) := by
          exact_mod_cast Finset.sum_range_succ (fun j => P2059291866887242269.f1 j) n
        have hS5nat : (∑ j ∈ Finset.range ((n - 5) + 1), P2059291866887242269.f1 j) = (∑ j ∈ Finset.range ((n - 6) + 1), P2059291866887242269.f1 j) + P2059291866887242269.f1 (n - 5) := by
          have e : (n - 5) + 1 = ((n - 6) + 1) + 1 := by omega
          have e2 : (n - 6) + 1 = n - 5 := by omega
          rw [e, Finset.sum_range_succ, e2]
        have hS5 : ((∑ j ∈ Finset.range ((n - 5) + 1), P2059291866887242269.f1 j) : ℤ) = ((∑ j ∈ Finset.range ((n - 6) + 1), P2059291866887242269.f1 j) : ℤ) + (P2059291866887242269.f1 (n - 5) : ℤ) := by
          exact_mod_cast hS5nat
        have hper : (P2059291866887242269.f1 n : ℤ) = (P2059291866887242269.f1 (n - 5) : ℤ) := by
          exact_mod_cast hperiod n hn6
        have hb := hbrec n hn6
        linarith [IH1, IH5, IH6, hSn, hS5, hper, hb]
      · have hnlt : n < 6 := by omega
        interval_cases n <;> norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5, hb0, hb1, hb2, hb3, hb4, hb5]
  intro n
  have hm := hmain n
  simp only [P2059291866887242269.a, A047326, A047326.P10885686397017012037.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  push_cast at hm
  exact hm

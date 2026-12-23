import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*(n-val(n+2, 4))]` -/
theorem A047395.P10334481709387869946.correct : A047395.P10334481709387869946.Spec := by
  intro n
  have hval0 : ∀ m : ℕ, ¬ 4 ∣ m → SequenceMachineLib.valuation m 4 = 0 := by
    intro m hm
    have hcond : ¬ (2 ≤ 4 ∧ 0 < m ∧ 4 ∣ m) := by
      intro h
      exact hm h.2.2
    rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
  have hvalpos : ∀ m : ℕ, 0 < m → 4 ∣ m → 1 ≤ SequenceMachineLib.valuation m 4 := by
    intro m hmpos hm
    have hcond : 2 ≤ 4 ∧ 0 < m ∧ 4 ∣ m := ⟨by norm_num, hmpos, hm⟩
    rw [SequenceMachineLib.valuation.eq_1, dif_pos hcond]
    omega
  have hf_formula : ∀ n, P10334481709387869946.f1 n =
      2 * ((n : ℤ) - ((SequenceMachineLib.valuation (n + 2) 4 : ℕ) : ℤ)) := by
    intro n
    simp [P10334481709387869946.f1]
  have hf_le : ∀ n, P10334481709387869946.f1 n ≤ 2 * (n : ℤ) := by
    intro n
    rw [hf_formula n]
    have h2 : (0 : ℤ) ≤ ((SequenceMachineLib.valuation (n + 2) 4 : ℕ) : ℤ) := by
      exact_mod_cast Nat.zero_le _
    linarith
  have hf_eq : ∀ n, ¬ 4 ∣ n + 2 → P10334481709387869946.f1 n = 2 * (n : ℤ) := by
    intro n hn
    rw [hf_formula n, hval0 _ hn]
    simp
  have hf_le_pred : ∀ n, 4 ∣ n + 2 → P10334481709387869946.f1 n ≤ 2 * ((n : ℤ) - 1) := by
    intro n hn
    rw [hf_formula n]
    have h1 : 1 ≤ SequenceMachineLib.valuation (n + 2) 4 := hvalpos _ (by omega) hn
    have hcast : (1 : ℤ) ≤ ((SequenceMachineLib.valuation (n + 2) 4 : ℕ) : ℤ) := by
      exact_mod_cast h1
    linarith
  have hchar : ∀ j, (∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j) ↔
      ¬ 4 ∣ j + 2 := by
    intro j
    constructor
    · intro hj hdvd
      have hj2 : 2 ≤ j := by
        have hle := Nat.le_of_dvd (show 0 < j + 2 by omega) hdvd
        omega
      have hlt := hj (j - 1) (by omega)
      have hnot : ¬ 4 ∣ (j - 1) + 2 := by omega
      have hfeq := hf_eq (j - 1) hnot
      have hle := hf_le_pred j hdvd
      have hcast : (((j - 1 : ℕ)) : ℤ) = (j : ℤ) - 1 := by omega
      rw [hfeq, hcast] at hlt
      linarith
    · intro hj l hl
      rw [hf_eq j hj]
      have hle := hf_le l
      have hcast : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      linarith
  have hcount : ∀ m, Nat.count
      (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j) m =
      m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : (fun j => ∀ l < j, P10334481709387869946.f1 l <
          P10334481709387869946.f1 j) m
      · have hdvd := (hchar m).mp hm
        rw [if_pos hm]
        omega
      · have hdvd : 4 ∣ m + 2 := by
          by_contra hnd
          exact hm ((hchar m).mpr hnd)
        rw [if_neg hm]
        omega
  have hnth : ∀ k, Nat.nth
      (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j) k =
      k + (k + 1) / 3 := by
    intro k
    have hpm : (fun j => ∀ l < j, P10334481709387869946.f1 l <
        P10334481709387869946.f1 j) (k + (k + 1) / 3) :=
      (hchar (k + (k + 1) / 3)).mpr (by omega)
    have hcnt : Nat.count
        (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j)
        (k + (k + 1) / 3) = k := by
      rw [hcount]
      omega
    have h : Nat.nth
        (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j)
        (Nat.count
          (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j)
          (k + (k + 1) / 3)) = k + (k + 1) / 3 :=
      Nat.nth_count hpm
    rw [hcnt] at h
    exact h
  have hrecord : ∀ k, P10334481709387869946.a k =
      2 * ((k + (k + 1) / 3 : ℕ) : ℤ) := by
    intro k
    have hdvd : ¬ 4 ∣ (k + (k + 1) / 3) + 2 := by omega
    have hf_at : P10334481709387869946.f1 (Nat.nth
        (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j) k) =
        2 * ((k + (k + 1) / 3 : ℕ) : ℤ) := by
      rw [hnth k]
      exact hf_eq _ hdvd
    have ha_eq : P10334481709387869946.a k = P10334481709387869946.f1
        (SequenceMachineLib.nth
          (fun j => ∀ l < j, P10334481709387869946.f1 l < P10334481709387869946.f1 j) k) := by
      simp only [P10334481709387869946.a, SequenceMachineLib.memo_apply]
    rw [ha_eq, SequenceMachineLib.nth_eq]
    exact hf_at
  have hb0 : A047395.P2627764212287270210.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) (n := 0) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simpa [A047395.P2627764212287270210.a] using h
  have hb1 : A047395.P2627764212287270210.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) (n := 1) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simpa [A047395.P2627764212287270210.a] using h
  have hb2 : A047395.P2627764212287270210.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) (n := 2) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simpa [A047395.P2627764212287270210.a] using h
  have hb3 : A047395.P2627764212287270210.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) (n := 3) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simpa [A047395.P2627764212287270210.a] using h
  have hb_small : ∀ n, n < 4 → A047395.P2627764212287270210.a n =
      2 * ((n + (n + 1) / 3 : ℕ) : ℤ) := by
    intro n hn
    interval_cases n <;> simp [hb0, hb1, hb2, hb3]
  have hb_step : ∀ n, 4 ≤ n → A047395.P2627764212287270210.a n =
      A047395.P2627764212287270210.a (n - 1) +
      A047395.P2627764212287270210.a (n - 3) -
      A047395.P2627764212287270210.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) (n := n) [0, 2, 6, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (by show (4 : ℕ) ≤ n; omega)
    simpa [A047395.P2627764212287270210.a,
      show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hb_eq : ∀ n, A047395.P2627764212287270210.a n =
      2 * ((n + (n + 1) / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · exact hb_small n hn
      · have hn4 : 4 ≤ n := by omega
        rw [hb_step n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega),
          ih (n - 4) (by omega)]
        have hnat : (n - 1 + (n - 1 + 1) / 3) + (n - 3 + (n - 3 + 1) / 3) =
            (n + (n + 1) / 3) + (n - 4 + (n - 4 + 1) / 3) := by omega
        have hcast : (((n - 1 + (n - 1 + 1) / 3 : ℕ) : ℤ) +
            ((n - 3 + (n - 3 + 1) / 3 : ℕ) : ℤ)) =
            (((n + (n + 1) / 3 : ℕ) : ℤ) +
            ((n - 4 + (n - 4 + 1) / 3 : ℕ) : ℤ)) := by
          exact_mod_cast hnat
        linarith
  simp only [A047395, Nat.add_sub_cancel]
  rw [hrecord n, hb_eq n]

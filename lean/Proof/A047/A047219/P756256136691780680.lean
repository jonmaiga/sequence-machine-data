import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[0, val(n²+n+3, 5)]` -/
theorem A047219.P756256136691780680.correct : A047219.P756256136691780680.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 5 ∣ l →
      SequenceMachineLib.valuation l 5 = SequenceMachineLib.valuation (l / 5) 5 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hdiv_iff : ∀ j : ℕ, 5 ∣ j ^ 2 + (j + 3) ↔ j % 5 = 1 ∨ j % 5 = 3 := by
    intro j
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ j = 5 * q + r :=
      ⟨j / 5, j % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 5).symm⟩
    have hexp : (5 * q + r) ^ 2 + ((5 * q + r) + 3) =
        5 * (5 * q ^ 2 + 2 * q * r + q) + (r ^ 2 + r + 3) := by ring
    interval_cases r <;> rw [hexp] <;> constructor <;> intro hcase <;> omega
  have hP : ∀ j : ℕ, (P756256136691780680.f1 j < P756256136691780680.f2 j) ↔
      j % 5 = 1 ∨ j % 5 = 3 := by
    intro j
    have hf1 : P756256136691780680.f1 j = 0 := by
      simp [P756256136691780680.f1]
    have hf2 : P756256136691780680.f2 j = SequenceMachineLib.valuation (j ^ 2 + (j + 3)) 5 := by
      simp [P756256136691780680.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt
      have hdvd : 5 ∣ j ^ 2 + (j + 3) := by
        by_contra hnd
        rw [hv0 _ hnd] at hlt
        omega
      exact (hdiv_iff j).mp hdvd
    · intro hmod
      have hdvd : 5 ∣ j ^ 2 + (j + 3) := (hdiv_iff j).mpr hmod
      have hpos : 0 < j ^ 2 + (j + 3) := by
        have hnn : 0 ≤ j ^ 2 := Nat.zero_le _
        omega
      rw [hv_step _ hpos hdvd]
      omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P756256136691780680.f1 j < P756256136691780680.f2 j) m =
        2 * (m / 5) + (m % 5) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm := (hP m).mp hif
        omega
      · have hm : ¬ (m % 5 = 1 ∨ m % 5 = 3) := by
          intro hm_or
          exact hif ((hP m).mpr hm_or)
        omega
  have hc_mod : (5 * (n / 2) + 1 + 2 * (n % 2)) % 5 = 1 ∨
      (5 * (n / 2) + 1 + 2 * (n % 2)) % 5 = 3 := by
    have hcase : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcase with h | h <;> omega
  have hcount_cand : Nat.count (fun j => P756256136691780680.f1 j < P756256136691780680.f2 j)
      (5 * (n / 2) + 1 + 2 * (n % 2)) = n := by
    have hcase : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcase with h | h <;> rw [hcountP] <;> omega
  have hnthP : Nat.nth (fun j => P756256136691780680.f1 j < P756256136691780680.f2 j) n =
      5 * (n / 2) + 1 + 2 * (n % 2) := by
    have hnth_count : Nat.nth (fun j => P756256136691780680.f1 j < P756256136691780680.f2 j)
        (Nat.count (fun j => P756256136691780680.f1 j < P756256136691780680.f2 j)
          (5 * (n / 2) + 1 + 2 * (n % 2))) = 5 * (n / 2) + 1 + 2 * (n % 2) := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hb0 : A047219.P1237294872039489274.a 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 2) + 5)
      (show (0 : ℕ) < ([1, 3] : List ℕ).length by decide)
    simpa [A047219.P1237294872039489274.a] using h0
  have hb1 : A047219.P1237294872039489274.a 1 = 3 := by
    have h1 := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 2) + 5)
      (show (1 : ℕ) < ([1, 3] : List ℕ).length by decide)
    simpa [A047219.P1237294872039489274.a] using h1
  have hb_step : ∀ k : ℕ, A047219.P1237294872039489274.a (k + 2) =
      A047219.P1237294872039489274.a k + 5 := by
    intro k
    have hlen : ([1, 3] : List ℕ).length ≤ k + 2 := by
      have h2 : ([1, 3] : List ℕ).length = 2 := rfl
      rw [h2]
      omega
    have hstep : SequenceMachineLib.rec ([1, 3] : List ℕ)
          (fun n (a : ℕ → ℕ) => a (n - 2) + 5) (k + 2) =
        SequenceMachineLib.rec ([1, 3] : List ℕ)
          (fun n (a : ℕ → ℕ) => a (n - 2) + 5) k + 5 := by
      rw [SequenceMachineLib.rec_of_le ([1, 3] : List ℕ)
        (fun n (a : ℕ → ℕ) => a (n - 2) + 5) hlen]
      simp [show k < k + 2 by omega]
    exact hstep
  have hpair : ∀ k : ℕ, A047219.P1237294872039489274.a k =
        5 * (k / 2) + 1 + 2 * (k % 2) ∧
      A047219.P1237294872039489274.a (k + 1) =
        5 * ((k + 1) / 2) + 1 + 2 * ((k + 1) % 2) := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show A047219.P1237294872039489274.a (k + 2) =
        5 * ((k + 2) / 2) + 1 + 2 * ((k + 2) % 2)
      rw [hb_step k, ih.1]
      omega
  have hB : ∀ k : ℕ, A047219.P1237294872039489274.a k =
      5 * (k / 2) + 1 + 2 * (k % 2) := fun k => (hpair k).1
  simp only [P756256136691780680.a, A047219, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hB n]

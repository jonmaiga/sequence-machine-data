import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[0, val(n²+1, 5)]` -/
theorem A047221.P1569009201210410068.correct : A047221.P1569009201210410068.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 5 ∣ l →
      SequenceMachineLib.valuation l 5 = SequenceMachineLib.valuation (l / 5) 5 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hdiv_iff : ∀ j : ℕ, 5 ∣ j ^ 2 + 1 ↔ j % 5 = 2 ∨ j % 5 = 3 := by
    intro j
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ j = 5 * q + r :=
      ⟨j / 5, j % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 5).symm⟩
    have hexp : (5 * q + r) ^ 2 + 1 =
        5 * (5 * q ^ 2 + 2 * q * r) + (r ^ 2 + 1) := by ring
    interval_cases r <;> rw [hexp] <;> constructor <;> intro hcase <;> omega
  have hP : ∀ j : ℕ, (P1569009201210410068.f1 j < P1569009201210410068.f2 j) ↔
      j % 5 = 2 ∨ j % 5 = 3 := by
    intro j
    have hf1 : P1569009201210410068.f1 j = 0 := by
      simp [P1569009201210410068.f1]
    have hf2 : P1569009201210410068.f2 j = SequenceMachineLib.valuation (j ^ 2 + 1) 5 := by
      simp [P1569009201210410068.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt
      have hdvd : 5 ∣ j ^ 2 + 1 := by
        by_contra hnd
        rw [hv0 _ hnd] at hlt
        omega
      exact (hdiv_iff j).mp hdvd
    · intro hmod
      have hdvd : 5 ∣ j ^ 2 + 1 := (hdiv_iff j).mpr hmod
      have hpos : 0 < j ^ 2 + 1 := by omega
      rw [hv_step _ hpos hdvd]
      omega
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P1569009201210410068.f1 j < P1569009201210410068.f2 j) m =
        2 * (m / 5) + (m % 5 - 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm := (hP m).mp hif
        omega
      · have hm : ¬ (m % 5 = 2 ∨ m % 5 = 3) := by
          intro hm_or
          exact hif ((hP m).mpr hm_or)
        omega
  have hc_mod : (5 * (n / 2) + 2 + (n % 2)) % 5 = 2 ∨
      (5 * (n / 2) + 2 + (n % 2)) % 5 = 3 := by
    have hcase : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcase with h | h <;> omega
  have hcount_cand : Nat.count (fun j => P1569009201210410068.f1 j < P1569009201210410068.f2 j)
      (5 * (n / 2) + 2 + (n % 2)) = n := by
    have hcase : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcase with h | h <;> rw [hcountP] <;> omega
  have hnthP : Nat.nth (fun j => P1569009201210410068.f1 j < P1569009201210410068.f2 j) n =
      5 * (n / 2) + 2 + (n % 2) := by
    have hnth_count : Nat.nth (fun j => P1569009201210410068.f1 j < P1569009201210410068.f2 j)
        (Nat.count (fun j => P1569009201210410068.f1 j < P1569009201210410068.f2 j)
          (5 * (n / 2) + 2 + (n % 2))) = 5 * (n / 2) + 2 + (n % 2) := by
      apply Nat.nth_count
      exact (hP _).mpr hc_mod
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hb0 : A047221.P6161046790502155535.a 0 = 2 := by
    have h0 := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n (a : ℕ → ℤ) => (5 * n : ℤ) - a (n - 1))
      (show (0 : ℕ) < ([2] : List ℤ).length by decide)
    simpa [A047221.P6161046790502155535.a] using h0
  have hb_succ : ∀ k : ℕ, A047221.P6161046790502155535.a (k + 1) =
      5 * ((k + 1 : ℕ) : ℤ) - A047221.P6161046790502155535.a k := by
    intro k
    have hlen : ([2] : List ℤ).length ≤ k + 1 := by
      have h2 : ([2] : List ℤ).length = 1 := rfl
      rw [h2]
      omega
    have hstep := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n (a : ℕ → ℤ) => (5 * n : ℤ) - a (n - 1)) hlen
    have hk : k < k + 1 := by omega
    simpa [A047221.P6161046790502155535.a, hk] using hstep
  have hb1 : A047221.P6161046790502155535.a 1 = 3 := by
    have h := hb_succ 0
    rw [hb0] at h
    simpa using h
  have hb_step : ∀ k : ℕ, A047221.P6161046790502155535.a (k + 1 + 1) =
      A047221.P6161046790502155535.a k + 5 := by
    intro k
    have h1 := hb_succ k
    have h2 := hb_succ (k + 1)
    push_cast at h1 h2
    linarith [h1, h2]
  have hpair : ∀ k : ℕ, A047221.P6161046790502155535.a k =
        ((5 * (k / 2) + 2 + k % 2 : ℕ) : ℤ) ∧
      A047221.P6161046790502155535.a (k + 1) =
        ((5 * ((k + 1) / 2) + 2 + (k + 1) % 2 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simp [hb0, hb1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hb_step k, ih.1]
      have hF : 5 * ((k + 1 + 1) / 2) + 2 + (k + 1 + 1) % 2 =
          (5 * (k / 2) + 2 + k % 2) + 5 := by omega
      rw [hF]
      push_cast
      ring
  have hB : ∀ k : ℕ, A047221.P6161046790502155535.a k =
      ((5 * (k / 2) + 2 + k % 2 : ℕ) : ℤ) := fun k => (hpair k).1
  simp only [P1569009201210410068.a, A047221, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP, hB n]

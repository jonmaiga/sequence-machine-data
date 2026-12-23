import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-val(n+1, 3)]+n` -/
theorem A047259.P10327239062055184835.correct : A047259.P10327239062055184835.Spec := by
  intro n
  have hf1 : ∀ j, P10327239062055184835.f1 j =
      (j : ℤ) - (SequenceMachineLib.valuation (j + 1) 3 : ℤ) := by
    intro j
    simp only [P10327239062055184835.f1, SequenceMachineLib.memo_apply]
  have hval0 : ∀ x : ℕ, ¬ 3 ∣ x → SequenceMachineLib.valuation x 3 = 0 := by
    intro x hx
    simp [SequenceMachineLib.valuation, hx]
  have hvalpos : ∀ x : ℕ, 0 < x → 3 ∣ x → 1 ≤ SequenceMachineLib.valuation x 3 := by
    intro x hx0 hx
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hx0, hx⟩]
    omega
  have hf1le : ∀ j, P10327239062055184835.f1 j ≤ (j : ℤ) := by
    intro j
    rw [hf1 j]
    have hnn : (0 : ℤ) ≤ (SequenceMachineLib.valuation (j + 1) 3 : ℤ) := by
      exact_mod_cast Nat.zero_le _
    omega
  have ha0 : A047259.P9768234234403488961.a 0 = 1 :=
    SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6)
      (n := 0) (by decide)
  have ha1 : A047259.P9768234234403488961.a 1 = 4 :=
    SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6)
      (n := 1) (by decide)
  have ha2 : A047259.P9768234234403488961.a 2 = 5 :=
    SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6)
      (n := 2) (by decide)
  have hformula : ∀ m, A047259.P9768234234403488961.a m =
      if m % 3 = 1 then 2 * m + 2 else 2 * m + 1 := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m < 3
    · interval_cases m <;> simp [ha0, ha1, ha2]
    · have hm3 : 3 ≤ m := by omega
      have hlen : ([1, 4, 5] : List ℕ).length ≤ m := by
        show 3 ≤ m
        omega
      have hrec := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ)
        (fun n a => a (n - 3) + 6) (n := m) hlen
      have hstep : A047259.P9768234234403488961.a m =
          A047259.P9768234234403488961.a (m - 3) + 6 := by
        simp only [A047259.P9768234234403488961.a]
        rw [hrec]
        simp [show m - 3 < m by omega]
      rw [hstep, ih (m - 3) (by omega)]
      have hmod : (m - 3) % 3 = m % 3 := by omega
      rw [hmod]
      split_ifs <;> omega
  set cand : ℕ := if n % 3 = 1 then n + 2 else n + 1 with hcand_def
  have hcand_spec : (n % 3 = 1 ∧ cand = n + 2) ∨ (n % 3 ≠ 1 ∧ cand = n + 1) := by
    by_cases h : n % 3 = 1
    · left
      exact ⟨h, by simp [hcand_def, h]⟩
    · right
      exact ⟨h, by simp [hcand_def, h]⟩
  have hps : (n : ℤ) < P10327239062055184835.f1 cand := by
    rcases hcand_spec with ⟨h1, hc⟩ | ⟨h1, hc⟩
    · have hndvd : ¬ 3 ∣ n + 2 + 1 := by
        rintro ⟨k, hk⟩
        omega
      rw [hc, hf1, hval0 _ hndvd]
      push_cast
      omega
    · have hndvd : ¬ 3 ∣ n + 1 + 1 := by
        rintro ⟨k, hk⟩
        omega
      rw [hc, hf1, hval0 _ hndvd]
      push_cast
      omega
  have hnot : ∀ m, m < cand → ¬ (n : ℤ) < P10327239062055184835.f1 m := by
    intro m hm hlt
    have hle := hf1le m
    rcases hcand_spec with ⟨h1, hc⟩ | ⟨h1, hc⟩
    · by_cases hmn : m ≤ n
      · have hmnz : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
        omega
      · have hm_eq : m = n + 1 := by omega
        subst hm_eq
        have hdvd : 3 ∣ n + 1 + 1 := ⟨n / 3 + 1, by omega⟩
        have hv := hvalpos (n + 1 + 1) (by omega) hdvd
        have hvz : (1 : ℤ) ≤ (SequenceMachineLib.valuation (n + 1 + 1) 3 : ℤ) := by
          exact_mod_cast hv
        rw [hf1] at hlt
        push_cast at hlt hvz
        omega
    · have hmn : m ≤ n := by omega
      have hmnz : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
      omega
  have hinf : ({j | (n : ℤ) < P10327239062055184835.f1 j}).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    refine ⟨3 * (b + n + 1), ?_, by omega⟩
    show (n : ℤ) < P10327239062055184835.f1 (3 * (b + n + 1))
    have hndvd : ¬ 3 ∣ 3 * (b + n + 1) + 1 := by
      rintro ⟨k, hk⟩
      omega
    rw [hf1, hval0 _ hndvd]
    push_cast
    omega
  have hc_gen : ∀ N : ℕ, (∀ m, m < N → ¬ (n : ℤ) < P10327239062055184835.f1 m) →
      Nat.count (fun j => (n : ℤ) < P10327239062055184835.f1 j) N = 0 := by
    intro N
    induction N with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro h
      have hk : ¬ (n : ℤ) < P10327239062055184835.f1 k := h k (by omega)
      have ih' := ih (fun m hm => h m (by omega))
      rw [Nat.count_succ, ih', if_neg hk]
  have hc0 : Nat.count (fun j => (n : ℤ) < P10327239062055184835.f1 j) cand = 0 :=
    hc_gen cand hnot
  have hnth : SequenceMachineLib.nth (fun j => (n : ℤ) < P10327239062055184835.f1 j) 0 = cand := by
    rw [SequenceMachineLib.nth_eq, ← hc0]
    first
      | exact Nat.nth_count hinf hps
      | exact Nat.nth_count hps hinf
      | exact Nat.nth_count hps
      | exact Nat.nth_count_of_infinite hinf hps
  have ha : P10327239062055184835.a n =
      if n % 3 = 1 then 2 * n + 2 else 2 * n + 1 := by
    have hna : P10327239062055184835.a n = cand + n := by
      simp only [P10327239062055184835.a, SequenceMachineLib.memo_apply, hnth]
    rw [hna]
    by_cases h : n % 3 = 1 <;> simp [hcand_def, h] <;> omega
  have hRHS : A047259 (n + 1) =
      ((if n % 3 = 1 then 2 * n + 2 else 2 * n + 1 : ℕ) : ℤ) := by
    have h1 : A047259 (n + 1) = (A047259.P9768234234403488961.a n : ℤ) := by
      simp [A047259]
    rw [h1, hformula n]
  rw [ha, hRHS]

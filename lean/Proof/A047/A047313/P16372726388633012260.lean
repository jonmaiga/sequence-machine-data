import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047359(n+1)]` -/
theorem A047313.P16372726388633012260.correct : A047313.P16372726388633012260.Spec := by
  intro n
  classical
  have hb_rec : ∀ m : ℕ, 4 ≤ m →
      A047359.P14873890226332443488.a m =
        A047359.P14873890226332443488.a (m - 1) +
        A047359.P14873890226332443488.a (m - 3) -
        A047359.P14873890226332443488.a (m - 4) := by
    intro m hm
    simp only [A047359.P14873890226332443488.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hc_rec : ∀ m : ℕ, 5 ≤ m →
      A047313.P15827640588781624304.a m =
        A047313.P15827640588781624304.a (m - 1) +
        A047313.P15827640588781624304.a (m - 4) -
        A047313.P15827640588781624304.a (m - 5) := by
    intro m hm
    simp only [A047313.P15827640588781624304.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
  have hb_form : ∀ m : ℕ,
      A047359.P14873890226332443488.a m =
        ((7 * (m / 3) + (if m % 3 = 0 then 0 else if m % 3 = 1 then 2 else 3) : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m <;>
          norm_num [A047359.P14873890226332443488.a, SequenceMachineLib.rec_of_lt]
      · push_neg at hm
        rw [hb_rec m hm, IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega)]
        have hcase : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hcase with h0 | h0 | h0
        · have e1 : (m - 1) % 3 = 2 := by omega
          have e2 : (m - 3) % 3 = 0 := by omega
          have e3 : (m - 4) % 3 = 2 := by omega
          have d1 : (m - 1) / 3 = m / 3 - 1 := by omega
          have d2 : (m - 3) / 3 = m / 3 - 1 := by omega
          have d3 : (m - 4) / 3 = m / 3 - 2 := by omega
          simp [h0, e1, e2, e3, d1, d2, d3] <;> omega
        · have e1 : (m - 1) % 3 = 0 := by omega
          have e2 : (m - 3) % 3 = 1 := by omega
          have e3 : (m - 4) % 3 = 0 := by omega
          have d1 : (m - 1) / 3 = m / 3 := by omega
          have d2 : (m - 3) / 3 = m / 3 - 1 := by omega
          have d3 : (m - 4) / 3 = m / 3 - 1 := by omega
          simp [h0, e1, e2, e3, d1, d2, d3] <;> omega
        · have e1 : (m - 1) % 3 = 1 := by omega
          have e2 : (m - 3) % 3 = 2 := by omega
          have e3 : (m - 4) % 3 = 1 := by omega
          have d1 : (m - 1) / 3 = m / 3 := by omega
          have d2 : (m - 3) / 3 = m / 3 - 1 := by omega
          have d3 : (m - 4) / 3 = m / 3 - 1 := by omega
          simp [h0, e1, e2, e3, d1, d2, d3] <;> omega
  have hc_form : ∀ m : ℕ,
      A047313.P15827640588781624304.a m =
        ((7 * (m / 4) + (if m % 4 = 0 then 1 else if m % 4 = 1 then 4 else if m % 4 = 2 then 5 else 6) : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 5
      · interval_cases m <;>
          norm_num [A047313.P15827640588781624304.a, SequenceMachineLib.rec_of_lt]
      · push_neg at hm
        rw [hc_rec m hm, IH (m - 1) (by omega), IH (m - 4) (by omega), IH (m - 5) (by omega)]
        have hcase : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hcase with h0 | h0 | h0 | h0
        · have e1 : (m - 1) % 4 = 3 := by omega
          have e4 : (m - 4) % 4 = 0 := by omega
          have e5 : (m - 5) % 4 = 3 := by omega
          have d1 : (m - 1) / 4 = m / 4 - 1 := by omega
          have d4 : (m - 4) / 4 = m / 4 - 1 := by omega
          have d5 : (m - 5) / 4 = m / 4 - 2 := by omega
          simp [h0, e1, e4, e5, d1, d4, d5] <;> omega
        · have e1 : (m - 1) % 4 = 0 := by omega
          have e4 : (m - 4) % 4 = 1 := by omega
          have e5 : (m - 5) % 4 = 0 := by omega
          have d1 : (m - 1) / 4 = m / 4 := by omega
          have d4 : (m - 4) / 4 = m / 4 - 1 := by omega
          have d5 : (m - 5) / 4 = m / 4 - 1 := by omega
          simp [h0, e1, e4, e5, d1, d4, d5] <;> omega
        · have e1 : (m - 1) % 4 = 1 := by omega
          have e4 : (m - 4) % 4 = 2 := by omega
          have e5 : (m - 5) % 4 = 1 := by omega
          have d1 : (m - 1) / 4 = m / 4 := by omega
          have d4 : (m - 4) / 4 = m / 4 - 1 := by omega
          have d5 : (m - 5) / 4 = m / 4 - 1 := by omega
          simp [h0, e1, e4, e5, d1, d4, d5] <;> omega
        · have e1 : (m - 1) % 4 = 2 := by omega
          have e4 : (m - 4) % 4 = 3 := by omega
          have e5 : (m - 5) % 4 = 2 := by omega
          have d1 : (m - 1) / 4 = m / 4 := by omega
          have d4 : (m - 4) / 4 = m / 4 - 1 := by omega
          have d5 : (m - 5) / 4 = m / 4 - 1 := by omega
          simp [h0, e1, e4, e5, d1, d4, d5] <;> omega
  have hf1 : ∀ j : ℕ, A047313.P16372726388633012260.f1 j =
      A047359.P14873890226332443488.a j := by
    intro j
    simp [A047313.P16372726388633012260.f1, A047359]
  have hb_mem : ∀ x : ℕ, x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 →
      ∃ j : ℕ, A047313.P16372726388633012260.f1 j = (x : ℤ) := by
    intro x hx
    rcases hx with hx | hx | hx
    · refine ⟨3 * (x / 7), ?_⟩
      rw [hf1, hb_form]
      have hd : (3 * (x / 7)) / 3 = x / 7 := by omega
      have hm : (3 * (x / 7)) % 3 = 0 := by omega
      rw [hd, hm]
      simp
      omega
    · refine ⟨3 * (x / 7) + 1, ?_⟩
      rw [hf1, hb_form]
      have hd : (3 * (x / 7) + 1) / 3 = x / 7 := by omega
      have hm : (3 * (x / 7) + 1) % 3 = 1 := by omega
      rw [hd, hm]
      simp
      omega
    · refine ⟨3 * (x / 7) + 2, ?_⟩
      rw [hf1, hb_form]
      have hd : (3 * (x / 7) + 2) / 3 = x / 7 := by omega
      have hm : (3 * (x / 7) + 2) % 3 = 2 := by omega
      rw [hd, hm]
      simp
      omega
  have hp_iff : ∀ x : ℕ,
      (∀ j, A047313.P16372726388633012260.f1 j ≠ (x : ℤ)) ↔
        (x % 7 = 1 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro h
      by_contra hcon
      have hres : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 := by
        have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
        omega
      obtain ⟨j, hj⟩ := hb_mem x hres
      exact h j hj
    · intro hx j hj
      rw [hf1 j, hb_form j] at hj
      have hnat : 7 * (j / 3) + (if j % 3 = 0 then 0 else if j % 3 = 1 then 2 else 3) = x := by
        exact_mod_cast hj
      have hjcase : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hjcase with hj3 | hj3 | hj3 <;>
        simp [hj3] at hnat <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, A047313.P16372726388633012260.f1 j ≠ (x : ℤ)) m =
        4 * (m / 7) + (if m % 7 = 0 then 0 else if m % 7 = 1 then 0 else if m % 7 = 2 then 1 else if m % 7 = 3 then 1 else if m % 7 = 4 then 1 else if m % 7 = 5 then 2 else 3) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      have hcase : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hcase with hm | hm | hm | hm | hm | hm | hm
      · have hpm : ¬ ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) := by
          rw [hp_iff]
          simp [hm]
        rw [if_neg hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 1 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by simp [hm])
        rw [if_pos hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 2 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ¬ ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) := by
          rw [hp_iff]
          simp [hm]
        rw [if_neg hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 3 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ¬ ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) := by
          rw [hp_iff]
          simp [hm]
        rw [if_neg hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 4 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by simp [hm])
        rw [if_pos hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 5 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by simp [hm])
        rw [if_pos hpm]
        have hd : (m + 1) / 7 = m / 7 := by omega
        have hm1 : (m + 1) % 7 = 6 := by omega
        simp [hm, hd, hm1] <;> omega
      · have hpm : ∀ j, A047313.P16372726388633012260.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by simp [hm])
        rw [if_pos hpm]
        have hd : (m + 1) / 7 = m / 7 + 1 := by omega
        have hm1 : (m + 1) % 7 = 0 := by omega
        simp [hm, hd, hm1] <;> omega
  set C : ℕ := 7 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 4 else if n % 4 = 2 then 5 else 6) with hCdef
  have hn4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hpC : ∀ j, A047313.P16372726388633012260.f1 j ≠ (C : ℤ) := by
    apply (hp_iff C).mpr
    rcases hn4 with hn | hn | hn | hn <;>
      simp [hCdef, hn] <;> omega
  have hcountC : Nat.count (fun x : ℕ => ∀ j, A047313.P16372726388633012260.f1 j ≠ (x : ℤ)) C = n := by
    rw [hcount]
    rcases hn4 with hn | hn | hn | hn
    · have hd : C / 7 = n / 4 := by simp [hCdef, hn] <;> omega
      have hm : C % 7 = 1 := by simp [hCdef, hn] <;> omega
      rw [hd, hm]
      simp <;> omega
    · have hd : C / 7 = n / 4 := by simp [hCdef, hn] <;> omega
      have hm : C % 7 = 4 := by simp [hCdef, hn] <;> omega
      rw [hd, hm]
      simp <;> omega
    · have hd : C / 7 = n / 4 := by simp [hCdef, hn] <;> omega
      have hm : C % 7 = 5 := by simp [hCdef, hn] <;> omega
      rw [hd, hm]
      simp <;> omega
    · have hd : C / 7 = n / 4 := by simp [hCdef, hn] <;> omega
      have hm : C % 7 = 6 := by simp [hCdef, hn] <;> omega
      rw [hd, hm]
      simp <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, A047313.P16372726388633012260.f1 j ≠ (x : ℤ)) n = C := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, A047313.P16372726388633012260.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha_nat : A047313.P16372726388633012260.a n = C := by
    simp only [A047313.P16372726388633012260.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
  have hRHS : A047313 (n + 1) = (C : ℤ) := by
    simp only [A047313, Nat.add_sub_cancel]
    rw [hc_form n, hCdef]
  rw [ha_nat, hRHS]

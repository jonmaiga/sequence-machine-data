import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-val(n+1, 7)]` -/
theorem A047304.P17105042832369299686.correct : A047304.P17105042832369299686.Spec := by
  intro n
  have hval0 : ∀ t : ℕ, ¬ 7 ∣ t → SequenceMachineLib.valuation t 7 = 0 := by
    intro t ht
    have hcond : ¬ (2 ≤ 7 ∧ 0 < t ∧ 7 ∣ t) := by
      intro h
      exact ht h.2.2
    rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
  have hvalpos : ∀ t : ℕ, 7 ∣ t → 0 < t → 0 < SequenceMachineLib.valuation t 7 := by
    intro t ht htpos
    have hcond : 2 ≤ 7 ∧ 0 < t ∧ 7 ∣ t := ⟨by norm_num, htpos, ht⟩
    rw [SequenceMachineLib.valuation.eq_1, dif_pos hcond]
    omega
  have hf : ∀ j : ℕ, P17105042832369299686.f1 j =
      ((j + 1 : ℕ) : ℤ) - (SequenceMachineLib.valuation (j + 1) 7 : ℤ) := by
    intro j
    simp [P17105042832369299686.f1]
  have hf0 : ∀ j : ℕ, ¬ 7 ∣ j + 1 → P17105042832369299686.f1 j = (j : ℤ) + 1 := by
    intro j hj
    rw [hf j, hval0 (j + 1) hj]
    simp
  have hfle : ∀ j : ℕ, P17105042832369299686.f1 j ≤ (j : ℤ) + 1 := by
    intro j
    rw [hf j]
    have hnn : (0 : ℤ) ≤ (SequenceMachineLib.valuation (j + 1) 7 : ℤ) :=
      Int.natCast_nonneg _
    push_cast
    omega
  have hfdvd : ∀ j : ℕ, 7 ∣ j + 1 → P17105042832369299686.f1 j ≤ (j : ℤ) := by
    intro j hj
    have hv := hvalpos (j + 1) hj (by omega)
    rw [hf j]
    have hvz : (1 : ℤ) ≤ (SequenceMachineLib.valuation (j + 1) 7 : ℤ) := by omega
    push_cast
    omega
  have hp_iff : ∀ j : ℕ,
      (∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j) ↔ ¬ 7 ∣ j + 1 := by
    intro j
    constructor
    · intro hj hdiv
      have hj6 : 6 ≤ j := by
        have hle := Nat.le_of_dvd (by omega : 0 < j + 1) hdiv
        omega
      have hnotj : ¬ 7 ∣ j := by omega
      have hlt := hj (j - 1) (by omega)
      have hfjm1 : P17105042832369299686.f1 (j - 1) = (j : ℤ) := by
        have h := hf0 (j - 1) (by omega)
        omega
      have hfj := hfdvd j hdiv
      omega
    · intro hnot l hl
      have hfj := hf0 j hnot
      have hfl := hfle l
      have hlz : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      omega
  have hdiv6 : ∀ k : ℕ, (k + 6) / 6 = k / 6 + 1 := by
    intro k
    omega
  have hm_form : ∀ k : ℕ, k + (k + 6) / 6 = 7 * (k / 6) + (k % 6) + 1 := by
    intro k
    have h1 := hdiv6 k
    have h2 := Nat.mod_add_div k 6
    omega
  have hm_notdvd : ∀ k : ℕ, ¬ 7 ∣ k + (k + 6) / 6 := by
    intro k
    rw [hm_form k]
    intro h
    obtain ⟨c, hc⟩ := h
    have hb := Nat.mod_lt k (show 0 < 6 by decide)
    omega
  have hm_succ5 : ∀ k : ℕ, k % 6 = 5 →
      (k + 1) + ((k + 1 + 6) / 6) = (k + (k + 6) / 6) + 2 := by
    intro k hr
    rw [hm_form (k + 1), hm_form k]
    have hb1 := Nat.mod_lt k (show 0 < 6 by decide)
    have hb2 := Nat.mod_lt (k + 1) (show 0 < 6 by decide)
    have e1 := Nat.mod_add_div k 6
    have e2 := Nat.mod_add_div (k + 1) 6
    omega
  have hm_succ_ne : ∀ k : ℕ, k % 6 ≠ 5 →
      (k + 1) + ((k + 1 + 6) / 6) = (k + (k + 6) / 6) + 1 := by
    intro k hr
    rw [hm_form (k + 1), hm_form k]
    have hb1 := Nat.mod_lt k (show 0 < 6 by decide)
    have hb2 := Nat.mod_lt (k + 1) (show 0 < 6 by decide)
    have e1 := Nat.mod_add_div k 6
    have e2 := Nat.mod_add_div (k + 1) 6
    omega
  have hm_mid_dvd : ∀ k : ℕ, k % 6 = 5 → 7 ∣ (k + (k + 6) / 6) + 1 := by
    intro k hr
    rw [hm_form k]
    refine ⟨k / 6 + 1, ?_⟩
    omega
  have hmain : ∀ n : ℕ, ¬ 7 ∣ n + (n + 6) / 6 ∧
      Nat.count (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
        ((n + (n + 6) / 6) - 1) = n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by decide, by simp [Nat.count]⟩
    | succ n ih =>
      obtain ⟨ihnot, ihcount⟩ := ih
      have hmpos : 1 ≤ n + (n + 6) / 6 := by omega
      have heqsub : (n + (n + 6) / 6) - 1 + 1 = n + (n + 6) / 6 := by omega
      have hpred : (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
          ((n + (n + 6) / 6) - 1) := by
        apply (hp_iff _).mpr
        rw [heqsub]
        exact ihnot
      have hcount_m : Nat.count
          (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
          (n + (n + 6) / 6) = n + 1 := by
        rw [← heqsub, Nat.count_succ, ihcount, if_pos hpred]
      by_cases hr : n % 6 = 5
      · have hm_succ := hm_succ5 n hr
        have hdiv_mid := hm_mid_dvd n hr
        refine ⟨hm_notdvd (n + 1), ?_⟩
        have harg : ((n + 1) + ((n + 1 + 6) / 6)) - 1 = (n + (n + 6) / 6) + 1 := by
          rw [hm_succ]
          omega
        have hnpred : ¬ (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
            (n + (n + 6) / 6) := by
          intro hh
          exact ((hp_iff _).mp hh) hdiv_mid
        rw [harg, Nat.count_succ, hcount_m, if_neg hnpred]
      · have hm_succ := hm_succ_ne n hr
        refine ⟨hm_notdvd (n + 1), ?_⟩
        have harg : ((n + 1) + ((n + 1 + 6) / 6)) - 1 = n + (n + 6) / 6 := by
          rw [hm_succ]
          omega
        rw [harg]
        exact hcount_m
  have hmpos : 1 ≤ n + (n + 6) / 6 := by omega
  have hp_final : (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
      ((n + (n + 6) / 6) - 1) := by
    apply (hp_iff _).mpr
    have heq : ((n + (n + 6) / 6) - 1) + 1 = n + (n + 6) / 6 := by omega
    rw [heq]
    exact (hmain n).1
  have hnot_final : ¬ 7 ∣ (((n + (n + 6) / 6) - 1) + 1) := (hp_iff _).mp hp_final
  have hnth : SequenceMachineLib.nth
      (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j) n =
      (n + (n + 6) / 6) - 1 := by
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
        (Nat.count (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j)
          ((n + (n + 6) / 6) - 1)) = (n + (n + 6) / 6) - 1 :=
      Nat.nth_count hp_final
    rw [(hmain n).2] at h
    exact h
  have ha_eq : P17105042832369299686.a n = ((n + (n + 6) / 6 : ℕ) : ℤ) := by
    have h1 : P17105042832369299686.a n = P17105042832369299686.f1
        (SequenceMachineLib.nth
          (fun j => ∀ l < j, P17105042832369299686.f1 l < P17105042832369299686.f1 j) n) := by
      simp [P17105042832369299686.a]
    rw [h1, hnth, hf0 _ hnot_final]
    omega
  have hR_eq : A047304 (n + 1) = ((n + (n + 6) / 6 : ℕ) : ℤ) := by
    have hfloor : ⌊((n : ℚ) + 6) / 6⌋ = (((n + 6) / 6 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hle_nat : (n + 6) / 6 * 6 ≤ n + 6 := by omega
      have hlt_nat : n + 6 < (((n + 6) / 6) + 1) * 6 := by omega
      have hle : (((n + 6) / 6 : ℕ) : ℚ) ≤ ((n : ℚ) + 6) / 6 := by
        have hcast : (((n + 6) / 6 : ℕ) : ℚ) * 6 ≤ (n : ℚ) + 6 := by
          exact_mod_cast hle_nat
        linarith
      have hlt : ((n : ℚ) + 6) / 6 < (((n + 6) / 6 : ℕ) : ℚ) + 1 := by
        have hcast : (n : ℚ) + 6 < ((((n + 6) / 6 : ℕ) : ℚ) + 1) * 6 := by
          exact_mod_cast hlt_nat
        linarith
      push_cast
      exact ⟨hle, hlt⟩
    simp only [A047304, Nat.add_sub_cancel,
      A047304.P14150596688592635380.a, SequenceMachineLib.memo_apply, hfloor] <;>
      push_cast <;> ring
  rw [ha_eq, hR_eq]

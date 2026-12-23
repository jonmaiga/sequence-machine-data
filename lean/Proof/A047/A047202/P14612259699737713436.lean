import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val((n+2)²+1, 5), 1]` -/
theorem A047202.P14612259699737713436.correct : A047202.P14612259699737713436.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    rw [dif_neg (fun h => hl h.2.2)]
  have hv_step : ∀ l : ℕ, 0 < l → 5 ∣ l →
      SequenceMachineLib.valuation l 5 = SequenceMachineLib.valuation (l / 5) 5 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hval : ∀ j : ℕ, SequenceMachineLib.valuation ((j + 2) ^ 2 + 1) 5 < 1 ↔
      ¬ 5 ∣ (j + 2) ^ 2 + 1 := by
    intro j
    constructor
    · intro hlt hdvd
      have hpos : 0 < (j + 2) ^ 2 + 1 := by omega
      rw [hv_step _ hpos hdvd] at hlt
      omega
    · intro hnd
      rw [hv0 _ hnd]
      omega
  have hP : ∀ j : ℕ, (P14612259699737713436.f1 j < P14612259699737713436.f2 j) ↔
      j % 5 ≠ 0 ∧ j % 5 ≠ 1 := by
    intro j
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ j = 5 * q + r := by
      refine ⟨j / 5, j % 5, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.div_add_mod j 5
      omega
    have hf1 : P14612259699737713436.f1 (5 * q + r) =
        SequenceMachineLib.valuation ((5 * q + r + 2) ^ 2 + 1) 5 := by
      simp [P14612259699737713436.f1]
    have hf2 : P14612259699737713436.f2 (5 * q + r) = 1 := by
      simp [P14612259699737713436.f2]
    have hmod : ((5 * q + r + 2) ^ 2 + 1) % 5 = ((r + 2) ^ 2 + 1) % 5 := by
      have hexp : (5 * q + r + 2) ^ 2 + 1 =
          5 * (5 * q ^ 2 + 2 * q * (r + 2)) + ((r + 2) ^ 2 + 1) := by ring
      rw [hexp]
      omega
    have hdvd : 5 ∣ (5 * q + r + 2) ^ 2 + 1 ↔ r = 0 ∨ r = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, hmod]
      interval_cases r <;> decide
    have hmodr : (5 * q + r) % 5 = r := by omega
    rw [hf1, hf2, hval (5 * q + r), hdvd, hmodr]
    simp only [not_or]
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j) m =
        3 * (m / 5) + (m % 5 - 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm := (hP m).mp hif
        omega
      · have hm : m % 5 = 0 ∨ m % 5 = 1 := by
          by_contra hc
          push_neg at hc
          exact hif ((hP m).mpr hc)
        omega
  have hcand_mod : (5 * (n / 3) + 2 + n % 3) % 5 ≠ 0 ∧
      (5 * (n / 3) + 2 + n % 3) % 5 ≠ 1 := by omega
  have hcandP : P14612259699737713436.f1 (5 * (n / 3) + 2 + n % 3) <
      P14612259699737713436.f2 (5 * (n / 3) + 2 + n % 3) := (hP _).mpr hcand_mod
  have hcount_cand : Nat.count
      (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j)
      (5 * (n / 3) + 2 + n % 3) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth
      (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j) n =
      5 * (n / 3) + 2 + n % 3 := by
    have hnth_count : Nat.nth
        (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j)
        (Nat.count (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j)
          (5 * (n / 3) + 2 + n % 3)) = 5 * (n / 3) + 2 + n % 3 :=
      Nat.nth_count hcandP
    rw [hcount_cand] at hnth_count
    exact hnth_count
  have hstep_eq : ∀ k : ℕ, 4 ≤ k →
      A047202.P12705462691346672858.a k =
        A047202.P12705462691346672858.a (k - 1) +
        A047202.P12705462691346672858.a (k - 3) -
        A047202.P12705462691346672858.a (k - 4) := by
    intro k hk
    have hlen : ([2, 3, 4, 7] : List ℤ).length = 4 := rfl
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by omega)
    show SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
      SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
      SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
      SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4)
    rw [h]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hrec_eq : ∀ k : ℕ, A047202.P12705462691346672858.a k =
      ((5 * (k / 3) + 2 + k % 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;>
          simp only [A047202.P12705462691346672858.a] <;>
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;>
          simp
      · have hk4 : 4 ≤ k := by omega
        rw [hstep_eq k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega),
          ih (k - 4) (by omega)]
        push_cast
        omega
  have ha_eq : P14612259699737713436.a n =
      Nat.nth (fun j => P14612259699737713436.f1 j < P14612259699737713436.f2 j) n := by
    simp only [P14612259699737713436.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hA_eq : A047202 (n + 1) =
      A047202.P12705462691346672858.a n := by
    simp [A047202]
  rw [ha_eq, hnthP, hA_eq, hrec_eq n]

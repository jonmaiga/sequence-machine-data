import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n^val(n+3, 5), 2]` -/
theorem A047207.P8635699544336386969.correct : A047207.P8635699544336386969.Spec := by
  intro n
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_step : ∀ l : ℕ, 0 < l → 5 ∣ l →
      SequenceMachineLib.valuation l 5 = SequenceMachineLib.valuation (l / 5) 5 + 1 := by
    intro l hl0 hld
    rw [SequenceMachineLib.valuation, dif_pos ⟨by norm_num, hl0, hld⟩]
  have hP : ∀ j : ℕ, (P8635699544336386969.f1 j < P8635699544336386969.f2 j) ↔ j % 5 ≠ 2 := by
    intro j
    have hf1 : P8635699544336386969.f1 j = j ^ SequenceMachineLib.valuation (j + 3) 5 := by
      simp [P8635699544336386969.f1]
    have hf2 : P8635699544336386969.f2 j = 2 := by
      simp [P8635699544336386969.f2]
    rw [hf1, hf2]
    constructor
    · intro hlt hbad
      have h5 : 5 ∣ j + 3 := by omega
      have hj2 : 2 ≤ j := by omega
      have hge1 : 1 ≤ SequenceMachineLib.valuation (j + 3) 5 := by
        rw [hv_step _ (by omega) h5]
        omega
      obtain ⟨k, hk⟩ : ∃ k, SequenceMachineLib.valuation (j + 3) 5 = k + 1 :=
        ⟨SequenceMachineLib.valuation (j + 3) 5 - 1, by omega⟩
      have hge2 : 2 ≤ j ^ SequenceMachineLib.valuation (j + 3) 5 := by
        rw [hk, pow_succ]
        have hjpos : 0 < j := by omega
        have hpos : 0 < j ^ k := pow_pos hjpos k
        have hpos1 : 1 ≤ j ^ k := hpos
        have hmul : 1 * 2 ≤ j ^ k * j := Nat.mul_le_mul hpos1 hj2
        exact hmul
      exact (not_lt.mpr hge2) hlt
    · intro hgood
      have hnot : ¬ 5 ∣ j + 3 := by omega
      rw [hv0 _ hnot]
      simp
  have hcountP : ∀ m : ℕ,
      Nat.count (fun j => P8635699544336386969.f1 j < P8635699544336386969.f2 j) m =
        m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hmgood : m % 5 ≠ 2 := (hP m).mp hif
        omega
      · have hmbad : m % 5 = 2 := by
          by_contra hne
          exact hif ((hP m).mpr hne)
        omega
  have hm_good_mod : (n + (n + 2) / 4) % 5 ≠ 2 := by omega
  have hcount_n : Nat.count (fun j => P8635699544336386969.f1 j < P8635699544336386969.f2 j)
      (n + (n + 2) / 4) = n := by
    rw [hcountP]
    omega
  have hnthP : Nat.nth (fun j => P8635699544336386969.f1 j < P8635699544336386969.f2 j) n =
      n + (n + 2) / 4 := by
    have hnth_count : Nat.nth (fun j => P8635699544336386969.f1 j < P8635699544336386969.f2 j)
        (Nat.count (fun j => P8635699544336386969.f1 j < P8635699544336386969.f2 j)
          (n + (n + 2) / 4)) = n + (n + 2) / 4 := by
      apply Nat.nth_count
      exact (hP _).mpr hm_good_mod
    rw [hcount_n] at hnth_count
    exact hnth_count
  have hrec : ∀ k : ℕ, A047207.P5182596554560112218.a k =
      (((k + (k + 2) / 4 : ℕ)) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk5 : k < 5
    · have hr := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hk5
      interval_cases k <;> norm_num [A047207.P5182596554560112218.a] at hr ⊢ <;> exact hr
    · have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ k := by
        show 5 ≤ k
        omega
      have hr := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlen
      simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega] at hr
      have hrecn : A047207.P5182596554560112218.a k =
          A047207.P5182596554560112218.a (k - 1) +
            A047207.P5182596554560112218.a (k - 4) -
            A047207.P5182596554560112218.a (k - 5) := hr
      rw [hrecn, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
      omega
  simp only [P8635699544336386969.a, A047207, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthP]
  exact (hrec n).symm

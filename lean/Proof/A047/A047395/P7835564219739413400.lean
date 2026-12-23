import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[gcd(2*n, val(n+2, 4))]` -/
theorem A047395.P7835564219739413400.correct : A047395.P7835564219739413400.Spec := by
  intro n
  have hV_half_bound : ∀ m, SequenceMachineLib.valuation m 4 ≤ m / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hcond : 2 ≤ 4 ∧ 0 < m ∧ 4 ∣ m
      · have hmpos : 0 < m := hcond.2.1
        have hdvd : 4 ∣ m := hcond.2.2
        have heq : SequenceMachineLib.valuation m 4 =
            SequenceMachineLib.valuation (m / 4) 4 + 1 := by
          rw [SequenceMachineLib.valuation.eq_1, dif_pos hcond]
        have hlt : m / 4 < m := by omega
        have ih' := ih (m / 4) hlt
        omega
      · have heq : SequenceMachineLib.valuation m 4 = 0 := by
          rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
        omega
  have hV_pos : ∀ m, 0 < m → 4 ∣ m → 0 < SequenceMachineLib.valuation m 4 := by
    intro m hmpos hdvd
    have hcond : 2 ≤ 4 ∧ 0 < m ∧ 4 ∣ m := ⟨by norm_num, hmpos, hdvd⟩
    have heq : SequenceMachineLib.valuation m 4 =
        SequenceMachineLib.valuation (m / 4) 4 + 1 := by
      rw [SequenceMachineLib.valuation.eq_1, dif_pos hcond]
    omega
  have hV_zero : ∀ m, 0 < m → ¬ 4 ∣ m → SequenceMachineLib.valuation m 4 = 0 := by
    intro m hmpos hdvd
    have hcond : ¬ (2 ≤ 4 ∧ 0 < m ∧ 4 ∣ m) := fun h => hdvd h.2.2
    rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
  have hf1_eq : ∀ j, P7835564219739413400.f1 j =
      Nat.gcd (2 * j) (SequenceMachineLib.valuation (j + 2) 4) := by
    intro j
    simp only [P7835564219739413400.f1, SequenceMachineLib.memo_apply]
  have hf1_of_not : ∀ j, ¬ 4 ∣ j + 2 → P7835564219739413400.f1 j = 2 * j := by
    intro j hj
    rw [hf1_eq j, hV_zero (j + 2) (by omega) hj]
    simp
  have hf1_le_half : ∀ j, 4 ∣ j + 2 →
      P7835564219739413400.f1 j ≤ (j + 2) / 2 := by
    intro j hj
    rw [hf1_eq j]
    exact le_trans (Nat.le_of_dvd (hV_pos (j + 2) (by omega) hj)
      (Nat.gcd_dvd_right _ _)) (hV_half_bound (j + 2))
  have hrec_iff : ∀ j, (∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j) ↔
      ¬ 4 ∣ j + 2 := by
    intro j
    constructor
    · intro hlead hdvd
      have hjge : 2 ≤ j := by omega
      have hnotprev : ¬ 4 ∣ (j - 1) + 2 := by omega
      have hprev : P7835564219739413400.f1 (j - 1) = 2 * (j - 1) :=
        hf1_of_not (j - 1) hnotprev
      have hlt := hlead (j - 1) (by omega)
      rw [hprev] at hlt
      have hle := hf1_le_half j hdvd
      omega
    · intro hnot l hl
      rw [hf1_of_not j hnot]
      by_cases hdvd_l : 4 ∣ l + 2
      · have hle := hf1_le_half l hdvd_l
        omega
      · rw [hf1_of_not l hdvd_l]
        omega
  have hcount_formula : ∀ m, Nat.count
      (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j) m =
      m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hdvd : 4 ∣ m + 2
      · have hnotp : ¬ ∀ l < m, P7835564219739413400.f1 l < P7835564219739413400.f1 m := by
          intro hp
          exact (hrec_iff m).mp hp hdvd
        rw [if_neg hnotp]
        omega
      · have hp : ∀ l < m, P7835564219739413400.f1 l < P7835564219739413400.f1 m :=
          (hrec_iff m).mpr hdvd
        rw [if_pos hp]
        omega
  have hnot_g : ¬ 4 ∣ (n + (n + 1) / 3) + 2 := by omega
  have hp_g : ∀ l < n + (n + 1) / 3,
      P7835564219739413400.f1 l < P7835564219739413400.f1 (n + (n + 1) / 3) :=
    (hrec_iff (n + (n + 1) / 3)).mpr hnot_g
  have hcount_g : Nat.count
      (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j)
      (n + (n + 1) / 3) = n := by
    rw [hcount_formula]
    omega
  have hnth : Nat.nth
      (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j) n =
      n + (n + 1) / 3 := by
    have h : Nat.nth
        (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j)
        (Nat.count
          (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j)
          (n + (n + 1) / 3)) = n + (n + 1) / 3 :=
      Nat.nth_count hp_g
    rw [hcount_g] at h
    exact h
  have ha : P7835564219739413400.a n = 2 * (n + (n + 1) / 3) := by
    have h1 : P7835564219739413400.a n = P7835564219739413400.f1 (Nat.nth
        (fun j => ∀ l < j, P7835564219739413400.f1 l < P7835564219739413400.f1 j) n) := by
      simp only [P7835564219739413400.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
    rw [h1, hnth]
    exact hf1_of_not _ hnot_g
  have hb0 : A047395.P2627764212287270210.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
  have hb1 : A047395.P2627764212287270210.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
  have hb2 : A047395.P2627764212287270210.a 2 = 6 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
  have hb3 : A047395.P2627764212287270210.a 3 = 8 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
  have hb_step : ∀ k, 4 ≤ k →
      A047395.P2627764212287270210.a k =
      A047395.P2627764212287270210.a (k - 1) +
        A047395.P2627764212287270210.a (k - 3) -
        A047395.P2627764212287270210.a (k - 4) := by
    intro k hk
    show SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k =
      SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 1) +
        SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 3) -
        SequenceMachineLib.rec ([0, 2, 6, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (k - 4)
    have hlen : ([0, 2, 6, 8] : List ℤ).length ≤ k := by
      have hlen4 : ([0, 2, 6, 8] : List ℤ).length = 4 := rfl
      omega
    have hrec := SequenceMachineLib.rec_of_le ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    rw [hrec]
    simp only [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
      if_pos (show k - 4 < k by omega)]
  have hb_formula : ∀ k, A047395.P2627764212287270210.a k =
      2 * ((k : ℤ) + (((k + 1) / 3 : ℕ) : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3]
      · have hk4 : 4 ≤ k := by omega
        rw [hb_step k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega),
          ih (k - 4) (by omega)]
        omega
  rw [ha]
  simp only [A047395, Nat.add_sub_cancel]
  rw [hb_formula n]
  push_cast; ring

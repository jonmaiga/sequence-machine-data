import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(∑[(-1)^n])+1]` with `a(0)=1` -/
theorem A047219.P414665121141967055.correct : A047219.P414665121141967055.Spec := by
  intro n
  have hEven1 : ¬ Even (1 : ℕ) := by
    rintro ⟨k, hk⟩
    omega
  have hsum : ∀ m, (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j) =
      if Even m then (1 : ℤ) else 0 := by
    intro m
    induction m with
    | zero =>
      simp [P414665121141967055.f2]
    | succ m IH =>
      rw [Finset.sum_range_succ]
      have hf2 : P414665121141967055.f2 (m + 1) = (-1 : ℤ) ^ (m + 1) := by
        simp [P414665121141967055.f2]
      rw [IH, hf2]
      rcases Nat.even_or_odd m with hEven | hOdd
      · obtain ⟨k, hk⟩ := hEven
        have hEven_m : Even m := ⟨k, hk⟩
        have hOddSucc : Odd (m + 1) := ⟨k, by omega⟩
        have hNot : ¬ Even (m + 1) := by
          rintro ⟨t, ht⟩
          omega
        simp [hEven_m, hNot, hOddSucc.neg_one_pow]
      · obtain ⟨k, hk⟩ := hOdd
        have hOdd_m : Odd m := ⟨k, hk⟩
        have hEvenSucc : Even (m + 1) := ⟨k + 1, by omega⟩
        have hNot : ¬ Even m := by
          rintro ⟨t, ht⟩
          omega
        simp [hEvenSucc, hNot, hEvenSucc.neg_one_pow]
  have htoNat : ∀ m, (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat =
      if Even m then 1 else 0 := by
    intro m
    rw [hsum m]
    split_ifs <;> simp
  have hf1_zero : P414665121141967055.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n f1 => f1 (∑ j ∈ Finset.range (n + 1), P414665121141967055.f2 j).toNat + 1)
      (show 0 < [1].length by decide)
    simpa [P414665121141967055.f1] using h
  have hf1_step : ∀ m, 1 ≤ m → P414665121141967055.f1 m =
      (if (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat < m then
        P414665121141967055.f1 (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat
      else 0) + 1 := by
    intro m hm
    have hlen : [1].length ≤ m := hm
    have h := SequenceMachineLib.rec_of_le [1]
      (fun n f1 => f1 (∑ j ∈ Finset.range (n + 1), P414665121141967055.f2 j).toNat + 1) hlen
    simpa [P414665121141967055.f1] using h
  have hf1_val : ∀ m, P414665121141967055.f1 m =
      if m = 0 then 1 else if Even m then 3 else 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [hf1_zero]
      · by_cases hm1 : m = 1
        · subst hm1
          rw [hf1_step 1 (by omega)]
          have hidx : (∑ j ∈ Finset.range (1 + 1), P414665121141967055.f2 j).toNat = 0 := by
            rw [htoNat 1]
            simp [hEven1]
          rw [hidx]
          simp [hf1_zero, hEven1]
        · have hm2 : 2 ≤ m := by omega
          by_cases hEven : Even m
          · have hidx : (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat = 1 := by
              rw [htoNat m]
              simp [hEven]
            have hidx_lt : (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat < m := by
              rw [hidx]
              omega
            have hf1idx : P414665121141967055.f1
                (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat = 2 := by
              rw [hidx]
              have hIH1 := IH 1 (by omega)
              rw [hIH1]
              simp [hEven1]
            rw [hf1_step m (by omega), if_pos hidx_lt, hf1idx, if_neg hm0, if_pos hEven]
          · have hidx : (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat = 0 := by
              rw [htoNat m]
              simp [hEven]
            have hidx_lt : (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat < m := by
              rw [hidx]
              omega
            have hf1idx : P414665121141967055.f1
                (∑ j ∈ Finset.range (m + 1), P414665121141967055.f2 j).toNat = 1 := by
              rw [hidx]
              have hIH0 := IH 0 (by omega)
              rw [hIH0]
              simp
            rw [hf1_step m (by omega), if_pos hidx_lt, hf1idx, if_neg hm0, if_neg hEven]
  have hf1_one : P414665121141967055.f1 1 = 2 := by
    have h := hf1_val 1
    simpa [hEven1] using h
  have hb0 : P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5)
      (show 0 < [1, 3].length by decide)
    simpa [P1237294872039489274.a] using h
  have hb1 : P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5)
      (show 1 < [1, 3].length by decide)
    simpa [P1237294872039489274.a] using h
  have hb_step : ∀ m, 2 ≤ m → P1237294872039489274.a m =
      P1237294872039489274.a (m - 2) + 5 := by
    intro m hm
    have hlen : [1, 3].length ≤ m := hm
    have h := SequenceMachineLib.rec_of_le [1, 3] (fun n a => a (n - 2) + 5) hlen
    simpa [P1237294872039489274.a, show m - 2 < m by omega] using h
  have ha_step : ∀ m, 1 ≤ m → P414665121141967055.a m =
      P414665121141967055.a (m - 1) + P414665121141967055.f1 m := by
    intro m hm
    have h1 : (m - 1) + 1 = m := by omega
    show (∑ j ∈ Finset.range (m + 1), P414665121141967055.f1 j) =
      (∑ j ∈ Finset.range ((m - 1) + 1), P414665121141967055.f1 j) +
        P414665121141967055.f1 m
    rw [h1, Finset.sum_range_succ]
  have ha_zero : P414665121141967055.a 0 = 1 := by
    simp [P414665121141967055.a, hf1_zero]
  have ha_one : P414665121141967055.a 1 = 3 := by
    have h := ha_step 1 (by omega)
    simpa [ha_zero, hf1_one] using h
  have ha_eq_b : ∀ m, P414665121141967055.a m = P1237294872039489274.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [ha_zero, hb0]
      · by_cases hm1 : m = 1
        · subst hm1
          rw [ha_one, hb1]
        · have hm2 : 2 ≤ m := by omega
          have hsum5 : P414665121141967055.f1 (m - 1) + P414665121141967055.f1 m = 5 := by
            rw [hf1_val (m - 1), hf1_val m]
            have hne1 : m - 1 ≠ 0 := by omega
            have hne : m ≠ 0 := by omega
            by_cases hEven : Even m
            · obtain ⟨k, hk⟩ := hEven
              have hEven_m : Even m := ⟨k, hk⟩
              have hNot : ¬ Even (m - 1) := by
                rintro ⟨t, ht⟩
                omega
              simp [hne1, hne, hNot, hEven_m]
            · have hEvenPred : Even (m - 1) := by
                rcases Nat.even_or_odd m with h | h
                · exact absurd h hEven
                · obtain ⟨k, hk⟩ := h
                  exact ⟨k, by omega⟩
              simp [hne1, hne, hEvenPred, hEven]
          have e1 := ha_step m (by omega)
          have e2 := ha_step (m - 1) (by omega)
          have hnm : m - 1 - 1 = m - 2 := by omega
          rw [hnm] at e2
          have e3 := hb_step m hm2
          have e4 := IH (m - 2) (by omega)
          omega
  have hsub : n + 1 - 1 = n := by omega
  simp [A047219, hsub, ha_eq_b n]

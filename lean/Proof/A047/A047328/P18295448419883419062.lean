import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4-a(a(n-4))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=1, a(4)=1` -/
theorem A047328.P18295448419883419062.correct : A047328.P18295448419883419062.Spec := by
  intro n
  have hf0 : P18295448419883419062.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) 0 (by decide)
    simpa [P18295448419883419062.f1] using h
  have hf1 : P18295448419883419062.f1 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) 1 (by decide)
    simpa [P18295448419883419062.f1] using h
  have hf2 : P18295448419883419062.f1 2 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) 2 (by decide)
    simpa [P18295448419883419062.f1] using h
  have hf3 : P18295448419883419062.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) 3 (by decide)
    simpa [P18295448419883419062.f1] using h
  have hf4 : P18295448419883419062.f1 4 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) 4 (by decide)
    simpa [P18295448419883419062.f1] using h
  have hb0 : A047328.P9193013736749707495.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb1 : A047328.P9193013736749707495.a 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb2 : A047328.P9193013736749707495.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb3 : A047328.P9193013736749707495.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hb4 : A047328.P9193013736749707495.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047328.P9193013736749707495.a] using h
  have hf_raw : ∀ k : ℕ, 5 ≤ k → P18295448419883419062.f1 k =
      4 - (if (P18295448419883419062.f1 (k - 4)).toNat < k then
        P18295448419883419062.f1 (P18295448419883419062.f1 (k - 4)).toNat else 0) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 3, 2, 1, 1] : List ℤ)
      (fun n f1 => 4 - f1 (f1 (n - 4)).toNat) k (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simp only [hlt] at h
    unfold P18295448419883419062.f1
    exact h
  have hb_rec : ∀ k : ℕ, 5 ≤ k →
      A047328.P9193013736749707495.a k =
        A047328.P9193013736749707495.a (k - 1) +
          A047328.P9193013736749707495.a (k - 4) -
            A047328.P9193013736749707495.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 3, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047328.P9193013736749707495.a, h1, h4, h5] using h
  have hf_mem : ∀ k : ℕ, 1 ≤ k →
      P18295448419883419062.f1 k = 1 ∨
        P18295448419883419062.f1 k = 2 ∨
          P18295448419883419062.f1 k = 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1
      by_cases hk5 : k < 5
      · interval_cases k <;> norm_num [hf1, hf2, hf3, hf4]
      · have hk5' : 5 ≤ k := by omega
        have hm := ih (k - 4) (by omega) (by omega)
        rcases hm with hm | hm | hm
        · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 1 := by omega
          have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
          rw [hf_raw k hk5', if_pos ht_lt, ht, hf1]
          norm_num
        · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 2 := by omega
          have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
          rw [hf_raw k hk5', if_pos ht_lt, ht, hf2]
          norm_num
        · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 3 := by omega
          have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
          rw [hf_raw k hk5', if_pos ht_lt, ht, hf3]
          norm_num
  have hf_period : ∀ k : ℕ, 5 ≤ k →
      P18295448419883419062.f1 k = P18295448419883419062.f1 (k - 4) := by
    intro k hk
    have hm := hf_mem (k - 4) (by omega)
    rcases hm with hm | hm | hm
    · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 1 := by omega
      have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
      rw [hf_raw k hk, if_pos ht_lt, ht, hf1, hm]
      norm_num
    · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 2 := by omega
      have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
      rw [hf_raw k hk, if_pos ht_lt, ht, hf2, hm]
      norm_num
    · have ht : (P18295448419883419062.f1 (k - 4)).toNat = 3 := by omega
      have ht_lt : (P18295448419883419062.f1 (k - 4)).toNat < k := by omega
      rw [hf_raw k hk, if_pos ht_lt, ht, hf3, hm]
      norm_num
  have h_main : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), P18295448419883419062.f1 j) =
        A047328.P9193013736749707495.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm5 : m < 5
      · interval_cases m <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hm5' : 5 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have e1 : (m - 1) + 1 = m := by omega
        have e5 : (m - 5) + 1 = m - 4 := by omega
        rw [e1] at ih1
        rw [e5] at ih5
        have hS4 : (∑ j ∈ Finset.range ((m - 4) + 1), P18295448419883419062.f1 j) =
            (∑ j ∈ Finset.range (m - 4), P18295448419883419062.f1 j) +
              P18295448419883419062.f1 (m - 4) :=
          Finset.sum_range_succ _ _
        have hb := hb_rec m hm5'
        have hper := hf_period m hm5'
        rw [Finset.sum_range_succ]
        omega
  have ha_eq : P18295448419883419062.a n =
      ∑ j ∈ Finset.range (n + 1), P18295448419883419062.f1 j := by
    simp only [P18295448419883419062.a, SequenceMachineLib.memo_apply]
  have hRHS : A047328 (n + 1) = A047328.P9193013736749707495.a n := by
    simp [A047328]
  rw [ha_eq, h_main n, hRHS]

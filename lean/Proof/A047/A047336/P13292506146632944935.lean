import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, (n+1)^3)]+n` -/
theorem A047336.P13292506146632944935.correct : A047336.P13292506146632944935.Spec := by
  intro n
  have aux_gcd_one : ∀ d c : ℕ, d ∣ 4 → d ∣ (2 * c + 1) → d = 1 := by
    intro d c hd4 hdodd
    have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
    have hpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0
        simp at hdodd
      · exact hdpos
    obtain ⟨a, ha⟩ := hd4
    obtain ⟨b, hb⟩ := hdodd
    interval_cases d <;> omega
  have hf_even : ∀ j : ℕ, Even j → P13292506146632944935.f1 j = 1 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hcube : Odd ((j + 1) ^ 3) := by
      refine ⟨4 * k ^ 3 + 6 * k ^ 2 + 3 * k, ?_⟩
      rw [hk]
      ring
    obtain ⟨c, hc⟩ := hcube
    simp only [P13292506146632944935.f1, SequenceMachineLib.memo_apply]
    exact aux_gcd_one _ c (Nat.gcd_dvd_left _ _)
      (by rw [← hc]; exact Nat.gcd_dvd_right _ _)
  have hf_odd : ∀ j : ℕ, Odd j → P13292506146632944935.f1 j = 4 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hdvd : 4 ∣ (j + 1) ^ 3 := by
      refine ⟨2 * (k + 1) ^ 3, ?_⟩
      rw [hk]
      ring
    simp only [P13292506146632944935.f1, SequenceMachineLib.memo_apply]
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_gcd dvd_rfl hdvd
  have hf_pair : ∀ k : ℕ,
      P13292506146632944935.f1 k + P13292506146632944935.f1 (k + 1) = 5 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨t, ht⟩ := hk
      have hodd : Odd (k + 1) := ⟨t, by rw [ht]; ring⟩
      rw [hf_even k ⟨t, ht⟩, hf_odd (k + 1) hodd]
    · obtain ⟨t, ht⟩ := hk
      have heven : Even (k + 1) := ⟨t + 1, by rw [ht]; ring⟩
      rw [hf_odd k ⟨t, ht⟩, hf_even (k + 1) heven]
  have hf0 : P13292506146632944935.f1 0 = 1 := hf_even 0 ⟨0, rfl⟩
  have hf1v : P13292506146632944935.f1 1 = 4 := hf_odd 1 ⟨0, rfl⟩
  have ha0 : P13292506146632944935.a 0 = 1 := by
    simp [P13292506146632944935.a, Finset.sum_range_succ, hf0]
  have ha1 : P13292506146632944935.a 1 = 6 := by
    simp [P13292506146632944935.a, Finset.sum_range_succ, hf0, hf1v]
  have hb0 : P15188184093084542706.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) (n := 0) (by decide)
    simp only [P15188184093084542706.a]
    rw [h]
    decide
  have hb1 : P15188184093084542706.a 1 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) (n := 1) (by decide)
    simp only [P15188184093084542706.a]
    rw [h]
    decide
  have hb_step : ∀ n : ℕ, 2 ≤ n →
      P15188184093084542706.a n = P15188184093084542706.a (n - 2) + 7 := by
    intro n hn
    have hle : ([1, 6] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 6] : List ℕ)
      (fun n a => a (n - 2) + 7) hle
    have hlt : n - 2 < n := by omega
    simp only [P15188184093084542706.a]
    rw [h]
    simp [hlt]
  have ha_step : ∀ n : ℕ, 2 ≤ n →
      P13292506146632944935.a n = P13292506146632944935.a (n - 2) + 7 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hpair : P13292506146632944935.f1 (m + 1) +
        P13292506146632944935.f1 (m + 2) = 5 := hf_pair (m + 1)
    have hs1 : (∑ j ∈ Finset.range (m + 2 + 1), P13292506146632944935.f1 j) =
        (∑ j ∈ Finset.range (m + 2), P13292506146632944935.f1 j) +
          P13292506146632944935.f1 (m + 2) := Finset.sum_range_succ _ _
    have hs2 : (∑ j ∈ Finset.range (m + 2), P13292506146632944935.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P13292506146632944935.f1 j) +
          P13292506146632944935.f1 (m + 1) := Finset.sum_range_succ _ _
    show (∑ j ∈ Finset.range (m + 2 + 1), P13292506146632944935.f1 j) + (m + 2) =
      (∑ j ∈ Finset.range (m + 1), P13292506146632944935.f1 j) + m + 7
    rw [hs1, hs2]
    omega
  have key : ∀ m : ℕ, P13292506146632944935.a m = P15188184093084542706.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 2
      · interval_cases m
        · rw [ha0, hb0]
        · rw [ha1, hb1]
      · have hm2 : 2 ≤ m := by omega
        rw [ha_step m hm2, hb_step m hm2, ih (m - 2) (by omega)]
  simp only [A047336, Nat.add_sub_cancel]
  rw [key n]

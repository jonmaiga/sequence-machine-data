import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(n, 2%(n+1))+1]` -/
theorem A047219.P7223896875341736356.correct : A047219.P7223896875341736356.Spec := by
  have hb0 : A047219.P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5) (n := 0) (by decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hb1 : A047219.P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3] (fun n a => a (n - 2) + 5) (n := 1) (by decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hb_step : ∀ n, A047219.P1237294872039489274.a (n + 1 + 1) =
      A047219.P1237294872039489274.a n + 5 := by
    intro n
    have hle : [1, 3].length ≤ n + 1 + 1 := by
      have hlen : [1, 3].length = 2 := rfl
      rw [hlen]
      omega
    have h := SequenceMachineLib.rec_of_le [1, 3] (fun n a => a (n - 2) + 5) (n := n + 1 + 1) hle
    have hn : n < n + 1 + 1 := by omega
    have hsub : n + 1 + 1 - 2 = n := by omega
    simpa [A047219.P1237294872039489274.a, hn, hsub] using h
  have hf : ∀ j, P7223896875341736356.f1 j = Nat.gcd j (2 % (j + 1)) + 1 := by
    intro j
    simp only [P7223896875341736356.f1, SequenceMachineLib.memo_apply]
  have hf_ge : ∀ j, 2 ≤ j → P7223896875341736356.f1 j = Nat.gcd j 2 + 1 := by
    intro j hj
    rw [hf j]
    have hmod : 2 % (j + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have hgcd_pos : ∀ j, 0 < Nat.gcd j 2 := by
    intro j
    rcases Nat.gcd_dvd_right j 2 with ⟨c, hc⟩
    by_cases hz : Nat.gcd j 2 = 0
    · simp [hz] at hc
    · omega
  have hgcd_even : ∀ j, 2 ∣ j → Nat.gcd j 2 = 2 := by
    intro j hj
    have h1 : 2 ∣ Nat.gcd j 2 := Nat.dvd_gcd hj (dvd_refl 2)
    have h2 : Nat.gcd j 2 ∣ 2 := Nat.gcd_dvd_right j 2
    have hle1 : Nat.gcd j 2 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hle2 : 2 ≤ Nat.gcd j 2 := Nat.le_of_dvd (hgcd_pos j) h1
    omega
  have hgcd_odd : ∀ j, ¬ 2 ∣ j → Nat.gcd j 2 = 1 := by
    intro j hj
    have h2 : Nat.gcd j 2 ∣ 2 := Nat.gcd_dvd_right j 2
    have hle : Nat.gcd j 2 ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hpos := hgcd_pos j
    have hne : Nat.gcd j 2 ≠ 2 := by
      intro hg
      apply hj
      rw [← hg]
      exact Nat.gcd_dvd_left j 2
    omega
  have hpair : ∀ n, P7223896875341736356.f1 (n + 1) + P7223896875341736356.f1 (n + 1 + 1) = 5 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      show P7223896875341736356.f1 1 + P7223896875341736356.f1 2 = 5
      rw [hf 1, hf 2]
      simp
    · have hmod : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by
        have hlt : (n + 1) % 2 < 2 := Nat.mod_lt (n + 1) (by norm_num)
        omega
      have hge1 : 2 ≤ n + 1 := by omega
      have hge2 : 2 ≤ n + 1 + 1 := by omega
      rcases hmod with hm | hm
      · have hdvd1 : 2 ∣ n + 1 := ⟨(n + 1) / 2, by omega⟩
        have hdvd2 : ¬ 2 ∣ n + 1 + 1 := by
          rintro ⟨c, hc⟩
          omega
        simp [hf_ge (n + 1) hge1, hf_ge (n + 1 + 1) hge2, hgcd_even (n + 1) hdvd1,
          hgcd_odd (n + 1 + 1) hdvd2]
      · have hdvd1 : ¬ 2 ∣ n + 1 := by
          rintro ⟨c, hc⟩
          omega
        have hdvd2 : 2 ∣ n + 1 + 1 := ⟨(n + 1 + 1) / 2, by omega⟩
        simp [hf_ge (n + 1) hge1, hf_ge (n + 1 + 1) hge2, hgcd_odd (n + 1) hdvd1,
          hgcd_even (n + 1 + 1) hdvd2]
  have ha_eq : ∀ n, P7223896875341736356.a n =
      ∑ j ∈ Finset.range (n + 1), P7223896875341736356.f1 j := by
    intro n
    simp only [P7223896875341736356.a, SequenceMachineLib.memo_apply]
  have hS0 : P7223896875341736356.a 0 = 1 := by
    rw [ha_eq 0, Finset.sum_range_one, hf 0]
    simp
  have hS1 : P7223896875341736356.a 1 = 3 := by
    rw [ha_eq 1, Finset.sum_range_succ, Finset.sum_range_one, hf 0, hf 1]
    simp
  have hSstep : ∀ n, P7223896875341736356.a (n + 1 + 1) = P7223896875341736356.a n + 5 := by
    intro n
    have hsum : (∑ j ∈ Finset.range (n + 1 + 1 + 1), P7223896875341736356.f1 j) =
        (∑ j ∈ Finset.range (n + 1), P7223896875341736356.f1 j) +
          (P7223896875341736356.f1 (n + 1) + P7223896875341736356.f1 (n + 1 + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rw [ha_eq (n + 1 + 1), ha_eq n, hsum, hpair n]
  have hmain : ∀ n, P7223896875341736356.a n = A047219.P1237294872039489274.a n ∧
      P7223896875341736356.a (n + 1) = A047219.P1237294872039489274.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hS0, hb0]
      · show P7223896875341736356.a 1 = A047219.P1237294872039489274.a 1
        rw [hS1, hb1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show P7223896875341736356.a (k + 1 + 1) = A047219.P1237294872039489274.a (k + 1 + 1)
      rw [hSstep k, hb_step k, ih.1]
  intro n
  simp only [A047219, Nat.add_sub_cancel]
  rw [(hmain n).1]

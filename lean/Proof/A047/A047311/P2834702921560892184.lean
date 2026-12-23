import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=4, a(1)=1, a(2)=1` -/
theorem A047311.P2834702921560892184.correct : A047311.P2834702921560892184.Spec := by
  intro n
  have hf0 : P2834702921560892184.f1 0 = 4 :=
    SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 0) (by decide)
  have hf1 : P2834702921560892184.f1 1 = 1 :=
    SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 1) (by decide)
  have hf2 : P2834702921560892184.f1 2 = 1 :=
    SequenceMachineLib.rec_of_lt ([4, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := 2) (by decide)
  have hfstep : ∀ m : ℕ, 3 ≤ m →
      P2834702921560892184.f1 m = Nat.lor 1 (P2834702921560892184.f1 (m - 3)) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([4, 1, 1] : List ℕ)
      (fun n g => Nat.lor 1 (g (n - 3))) (n := m) (by simpa using hm)
    simp only [P2834702921560892184.f1]
    rw [h]
    simp [show m - 3 < m by omega]
  have hf : ∀ m : ℕ, P2834702921560892184.f1 m =
      if m % 3 = 0 then (if m = 0 then 4 else 5) else 1 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 3
    · interval_cases m <;> norm_num [hf0, hf1, hf2]
    · have hm3 : 3 ≤ m := by omega
      rw [hfstep m hm3, ih (m - 3) (by omega)]
      by_cases hmod0 : m % 3 = 0
      · have hne3 : (m - 3) % 3 = 0 := by omega
        rw [if_pos hne3, if_pos hmod0]
        by_cases hz : m - 3 = 0
        · rw [if_pos hz, if_neg (show m ≠ 0 by omega)]
          decide
        · rw [if_neg hz, if_neg (show m ≠ 0 by omega)]
          decide
      · have hne3 : (m - 3) % 3 ≠ 0 := by omega
        rw [if_neg hne3, if_neg hmod0]
        decide
  have hb0 : P14346593823484831739.a 0 = 4 :=
    SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n g => g (n - 1) + g (n - 3) - g (n - 4)) (n := 0) (by decide)
  have hb1 : P14346593823484831739.a 1 = 5 :=
    SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n g => g (n - 1) + g (n - 3) - g (n - 4)) (n := 1) (by decide)
  have hb2 : P14346593823484831739.a 2 = 6 :=
    SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n g => g (n - 1) + g (n - 3) - g (n - 4)) (n := 2) (by decide)
  have hb3 : P14346593823484831739.a 3 = 11 :=
    SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n g => g (n - 1) + g (n - 3) - g (n - 4)) (n := 3) (by decide)
  have hb_step : ∀ m : ℕ, 4 ≤ m →
      P14346593823484831739.a m =
        P14346593823484831739.a (m - 1) +
        P14346593823484831739.a (m - 3) -
        P14346593823484831739.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n g => g (n - 1) + g (n - 3) - g (n - 4)) (n := m) (by simpa using hm)
    simp only [P14346593823484831739.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hf3 : P2834702921560892184.f1 3 = 5 := by
    rw [hf 3]
    norm_num
  have ha0 : P2834702921560892184.a 0 = 4 := by
    show (∑ j ∈ Finset.range (0 + 1), P2834702921560892184.f1 j) = 4
    simp [Finset.sum_range_succ, hf0]
  have ha1 : P2834702921560892184.a 1 = 5 := by
    show (∑ j ∈ Finset.range (1 + 1), P2834702921560892184.f1 j) = 5
    simp [Finset.sum_range_succ, hf0, hf1]
  have ha2 : P2834702921560892184.a 2 = 6 := by
    show (∑ j ∈ Finset.range (2 + 1), P2834702921560892184.f1 j) = 6
    simp [Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P2834702921560892184.a 3 = 11 := by
    show (∑ j ∈ Finset.range (3 + 1), P2834702921560892184.f1 j) = 11
    simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hsum_succ : ∀ k : ℕ, 1 ≤ k →
      P2834702921560892184.a k =
        P2834702921560892184.a (k - 1) + P2834702921560892184.f1 k := by
    intro k hk
    show (∑ j ∈ Finset.range (k + 1), P2834702921560892184.f1 j) =
      (∑ j ∈ Finset.range ((k - 1) + 1), P2834702921560892184.f1 j) +
        P2834702921560892184.f1 k
    have hkk : (k - 1) + 1 = k := by omega
    rw [hkk, Finset.sum_range_succ]
  have hf_eq : ∀ m : ℕ, 4 ≤ m →
      P2834702921560892184.f1 m = P2834702921560892184.f1 (m - 3) := by
    intro m hm
    rw [hf m, hf (m - 3)]
    by_cases hmod0 : m % 3 = 0
    · have hne3 : (m - 3) % 3 = 0 := by omega
      rw [if_pos hmod0, if_pos hne3,
        if_neg (show m ≠ 0 by omega), if_neg (show m - 3 ≠ 0 by omega)]
    · have hne3 : (m - 3) % 3 ≠ 0 := by omega
      rw [if_neg hmod0, if_neg hne3]
  have main : ∀ k : ℕ, (P2834702921560892184.a k : ℤ) =
      P14346593823484831739.a k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · have hk4 : 4 ≤ k := by omega
      have hSn := hsum_succ k (by omega)
      have hS3 := hsum_succ (k - 3) (by omega)
      have he : k - 3 - 1 = k - 4 := by omega
      rw [he] at hS3
      have hfe := hf_eq k hk4
      have hnat : P2834702921560892184.a k + P2834702921560892184.a (k - 4) =
          P2834702921560892184.a (k - 1) + P2834702921560892184.a (k - 3) := by
        omega
      have hcast : (P2834702921560892184.a k : ℤ) +
          (P2834702921560892184.a (k - 4) : ℤ) =
          (P2834702921560892184.a (k - 1) : ℤ) +
            (P2834702921560892184.a (k - 3) : ℤ) := by
        exact_mod_cast hnat
      rw [hb_step k hk4, ← ih (k - 1) (by omega), ← ih (k - 3) (by omega),
        ← ih (k - 4) (by omega)]
      omega
  rw [main n]
  simp only [A047311, Nat.add_sub_cancel]

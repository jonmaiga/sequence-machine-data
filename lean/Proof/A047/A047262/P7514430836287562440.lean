import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[n]+1)]-1` -/
theorem A047262.P7514430836287562440.correct : A047262.P7514430836287562440.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P7514430836287562440.f2 j = j := by
    intro j
    simp [P7514430836287562440.f2]
  have hf1def : ∀ j : ℕ, P7514430836287562440.f1 j =
      Nat.gcd 2 ((∑ i ∈ Finset.range (j + 1), i) + 1) := by
    intro j
    simp only [P7514430836287562440.f1, SequenceMachineLib.memo_apply, hf2]
  have hT : ∀ j : ℕ, (∑ i ∈ Finset.range (j + 1), i) * 2 = j * (j + 1) := by
    intro j
    induction j with
    | zero =>
      simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      ring_nf at ih ⊢
      omega
  have hgcd2 : ∀ X : ℕ, Nat.gcd 2 X = if X % 2 = 0 then 2 else 1 := by
    intro X
    by_cases hX : X % 2 = 0
    · rw [if_pos hX]
      have hdvd : 2 ∣ X := ⟨X / 2, by omega⟩
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left 2 X
      · exact Nat.dvd_gcd (dvd_refl 2) hdvd
    · rw [if_neg hX]
      have hdvd2 : Nat.gcd 2 X ∣ 2 := Nat.gcd_dvd_left 2 X
      have hle : Nat.gcd 2 X ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      have hne : Nat.gcd 2 X ≠ 0 := by
        intro hg
        have hbad := (Nat.gcd_eq_zero_iff.mp hg).1
        norm_num at hbad
      have hpos : 0 < Nat.gcd 2 X := Nat.pos_of_ne_zero hne
      have hcases : Nat.gcd 2 X = 1 ∨ Nat.gcd 2 X = 2 := by omega
      rcases hcases with h | h
      · exact h
      · exfalso
        apply hX
        have hdvdX : Nat.gcd 2 X ∣ X := Nat.gcd_dvd_right 2 X
        rw [h] at hdvdX
        obtain ⟨k, hk⟩ := hdvdX
        omega
  have hf1_add4 : ∀ j : ℕ, P7514430836287562440.f1 (j + 4) =
      P7514430836287562440.f1 j := by
    intro j
    have h1 := hT (j + 4)
    have h0 := hT j
    have hexp : (j + 4) * ((j + 4) + 1) = j * (j + 1) + (8 * j + 20) := by ring
    have hdiff : (∑ i ∈ Finset.range (j + 4 + 1), i) =
        (∑ i ∈ Finset.range (j + 1), i) + (4 * j + 10) := by omega
    have hpar : ((∑ i ∈ Finset.range (j + 4 + 1), i) + 1) % 2 =
        ((∑ i ∈ Finset.range (j + 1), i) + 1) % 2 := by
      rw [hdiff]
      omega
    simp only [hf1def, hgcd2, hpar]
  have hf10 : P7514430836287562440.f1 0 = 1 := by
    rw [hf1def]
    norm_num [Finset.sum_range_succ]
  have hf11 : P7514430836287562440.f1 1 = 2 := by
    rw [hf1def]
    norm_num [Finset.sum_range_succ]
  have hf12 : P7514430836287562440.f1 2 = 2 := by
    rw [hf1def]
    norm_num [Finset.sum_range_succ]
  have hf13 : P7514430836287562440.f1 3 = 1 := by
    rw [hf1def]
    norm_num [Finset.sum_range_succ]
  have hf1_qr : ∀ q r : ℕ, P7514430836287562440.f1 (4 * q + r) =
      P7514430836287562440.f1 r := by
    intro q
    induction q with
    | zero =>
      intro r
      simp
    | succ q ih =>
      intro r
      have harg : 4 * (q + 1) + r = (4 * q + r) + 4 := by ring
      rw [harg, hf1_add4, ih]
  have hf1_formula : ∀ j : ℕ, P7514430836287562440.f1 j =
      if j % 4 = 1 ∨ j % 4 = 2 then 2 else 1 := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 4 ∧ j = 4 * q + r :=
      ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hj
    rw [hf1_qr]
    have hmod : (4 * q + r) % 4 = r := by omega
    rw [hmod]
    interval_cases r <;> simp [hf10, hf11, hf12, hf13]
  have hexpand : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 4 + 1), P7514430836287562440.f1 j) =
      (∑ j ∈ Finset.range (m + 1), P7514430836287562440.f1 j) +
        (P7514430836287562440.f1 (m + 1) + P7514430836287562440.f1 (m + 2) +
          P7514430836287562440.f1 (m + 3) + P7514430836287562440.f1 (m + 4)) := by
    intro m
    have s4 : (∑ j ∈ Finset.range (m + 4 + 1), P7514430836287562440.f1 j) =
        (∑ j ∈ Finset.range (m + 4), P7514430836287562440.f1 j) +
          P7514430836287562440.f1 (m + 4) :=
      Finset.sum_range_succ _ _
    have s3 : (∑ j ∈ Finset.range (m + 4), P7514430836287562440.f1 j) =
        (∑ j ∈ Finset.range (m + 3), P7514430836287562440.f1 j) +
          P7514430836287562440.f1 (m + 3) :=
      Finset.sum_range_succ _ _
    have s2 : (∑ j ∈ Finset.range (m + 3), P7514430836287562440.f1 j) =
        (∑ j ∈ Finset.range (m + 2), P7514430836287562440.f1 j) +
          P7514430836287562440.f1 (m + 2) :=
      Finset.sum_range_succ _ _
    have s1 : (∑ j ∈ Finset.range (m + 2), P7514430836287562440.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P7514430836287562440.f1 j) +
          P7514430836287562440.f1 (m + 1) :=
      Finset.sum_range_succ _ _
    rw [s4, s3, s2, s1] <;> ring
  have hS4 : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 4 + 1), P7514430836287562440.f1 j) =
      (∑ j ∈ Finset.range (m + 1), P7514430836287562440.f1 j) + 6 := by
    intro m
    rw [hexpand m, hf1_formula (m + 1), hf1_formula (m + 2), hf1_formula (m + 3),
      hf1_formula (m + 4)]
    have hm4 : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    split_ifs <;> omega
  have hb_succ4 : ∀ m : ℕ, A047262.P17301446676815896594.a (m + 4) =
      A047262.P17301446676815896594.a m + 6 := by
    intro m
    have hrec := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := m + 4) (Nat.le_add_left 4 m)
    have hm : m < m + 4 := by omega
    simp only [A047262.P17301446676815896594.a]
    rw [hrec] <;> simp [hm]
  have hb0 : A047262.P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hb1 : A047262.P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hb2 : A047262.P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hb3 : A047262.P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 4, 5]
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047262.P17301446676815896594.a] using h
  have hmain : ∀ k : ℕ, A047262.P17301446676815896594.a k + 1 =
      ∑ j ∈ Finset.range (k + 1), P7514430836287562440.f1 j := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkcases with rfl | rfl | rfl | rfl <;>
        simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hf10, hf11, hf12, hf13]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 4 := ⟨k - 4, by omega⟩
      have ihm := ih m (by omega)
      rw [hb_succ4 m, hS4 m] <;> omega
  have hcast : ((∑ j ∈ Finset.range (n + 1), P7514430836287562440.f1 j : ℕ) : ℤ) =
      (A047262.P17301446676815896594.a n : ℤ) + 1 := by
    have hBn := hmain n
    omega
  simp only [P7514430836287562440.a, SequenceMachineLib.memo_apply,
    A047262, Nat.add_sub_cancel]
  omega

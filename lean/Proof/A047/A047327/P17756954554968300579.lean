import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A040187(a(n-1))]` with `a(0)=3` -/
theorem A047327.P17756954554968300579.correct : A047327.P17756954554968300579.Spec := by
  intro n
  have hC1 : A040187.P16079794214572936351.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(14 : ℕ), 4, 1, 2, 2, 1, 4, 28] (fun n a => a (n - 7)) (n := 1) (by decide)
    simpa [A040187.P16079794214572936351.a] using h
  have hC2 : A040187.P16079794214572936351.a 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(14 : ℕ), 4, 1, 2, 2, 1, 4, 28] (fun n a => a (n - 7)) (n := 2) (by decide)
    simpa [A040187.P16079794214572936351.a] using h
  have hC3 : A040187.P16079794214572936351.a 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(14 : ℕ), 4, 1, 2, 2, 1, 4, 28] (fun n a => a (n - 7)) (n := 3) (by decide)
    simpa [A040187.P16079794214572936351.a] using h
  have hC4 : A040187.P16079794214572936351.a 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(14 : ℕ), 4, 1, 2, 2, 1, 4, 28] (fun n a => a (n - 7)) (n := 4) (by decide)
    simpa [A040187.P16079794214572936351.a] using h
  have hA1 : A040187 1 = 4 := by simp [A040187, hC1]
  have hA2 : A040187 2 = 1 := by simp [A040187, hC2]
  have hA3 : A040187 3 = 2 := by simp [A040187, hC3]
  have hA4 : A040187 4 = 2 := by simp [A040187, hC4]
  have hB0 : P5576792846900131779.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P5576792846900131779.a] using h
  have hB1 : P5576792846900131779.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P5576792846900131779.a] using h
  have hB2 : P5576792846900131779.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P5576792846900131779.a] using h
  have hB3 : P5576792846900131779.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P5576792846900131779.a] using h
  have hBrec : ∀ k, P5576792846900131779.a (k + 4) = P5576792846900131779.a (k + 3) + P5576792846900131779.a (k + 1) - P5576792846900131779.a k := by
    intro k
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k + 4) (Nat.le_add_left 4 k)
    simpa [P5576792846900131779.a] using h
  have hF0 : P17756954554968300579.f1 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n f1 => A040187 (f1 (n - 1)).toNat) (n := 0) (by decide)
    simpa [P17756954554968300579.f1] using h
  have hFsucc : ∀ k, P17756954554968300579.f1 (k + 1) = A040187 (P17756954554968300579.f1 k).toNat := by
    intro k
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n f1 => A040187 (f1 (n - 1)).toNat) (n := k + 1) (Nat.le_add_left 1 k)
    simpa [P17756954554968300579.f1] using h
  have hF1 : P17756954554968300579.f1 1 = 2 := by
    have h := hFsucc 0
    rw [hF0] at h
    simpa [hA3] using h
  have hF2 : P17756954554968300579.f1 2 = 1 := by
    have h := hFsucc 1
    rw [hF1] at h
    simpa [hA2] using h
  have hF3 : P17756954554968300579.f1 3 = 4 := by
    have h := hFsucc 2
    rw [hF2] at h
    simpa [hA1] using h
  have hF4 : P17756954554968300579.f1 4 = 2 := by
    have h := hFsucc 3
    rw [hF3] at h
    simpa [hA4] using h
  have hbase : ∀ m, m < 4 → (∑ j ∈ Finset.range (m + 1), P17756954554968300579.f1 j = P5576792846900131779.a m) ∧ (4 ≤ m → P17756954554968300579.f1 m = P17756954554968300579.f1 (m - 3)) := by
    intro m hm
    interval_cases m
    · constructor
      · simp [Finset.sum_range_succ, hF0, hB0]
      · intro h4
        exfalso
        omega
    · constructor
      · simp [Finset.sum_range_succ, hF0, hF1, hB1]
      · intro h4
        exfalso
        omega
    · constructor
      · simp [Finset.sum_range_succ, hF0, hF1, hF2, hB2]
      · intro h4
        exfalso
        omega
    · constructor
      · simp [Finset.sum_range_succ, hF0, hF1, hF2, hF3, hB3]
      · intro h4
        exfalso
        omega
  have hkeyb : ∀ N m, m ≤ N → (∑ j ∈ Finset.range (m + 1), P17756954554968300579.f1 j = P5576792846900131779.a m) ∧ (4 ≤ m → P17756954554968300579.f1 m = P17756954554968300579.f1 (m - 3)) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      exact hbase m (by omega)
    | succ N ihN =>
      intro m hm
      by_cases hm4 : m < 4
      · exact hbase m hm4
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
        have ihk := ihN k (by omega)
        have ihk1 := ihN (k + 1) (by omega)
        have ihk3 := ihN (k + 3) (by omega)
        have hper : P17756954554968300579.f1 (k + 4) = P17756954554968300579.f1 (k + 1) := by
          by_cases hk : k = 0
          · subst hk
            show P17756954554968300579.f1 4 = P17756954554968300579.f1 1
            rw [hF4, hF1]
          · have hper3 : P17756954554968300579.f1 (k + 3) = P17756954554968300579.f1 k := by
              have h := ihk3.2 (by omega)
              simpa using h
            have e1 := hFsucc (k + 3)
            have e2 := hFsucc k
            rw [hper3] at e1
            exact e1.trans e2.symm
        constructor
        · have hsum4 : (∑ j ∈ Finset.range (k + 4 + 1), P17756954554968300579.f1 j) = (∑ j ∈ Finset.range (k + 3 + 1), P17756954554968300579.f1 j) + P17756954554968300579.f1 (k + 4) := Finset.sum_range_succ _ _
          have hsum1 : (∑ j ∈ Finset.range (k + 1 + 1), P17756954554968300579.f1 j) = (∑ j ∈ Finset.range (k + 1), P17756954554968300579.f1 j) + P17756954554968300579.f1 (k + 1) := Finset.sum_range_succ _ _
          have hdiff : P5576792846900131779.a k + P17756954554968300579.f1 (k + 1) = P5576792846900131779.a (k + 1) := by
            rw [← ihk.1, ← hsum1, ihk1.1]
          rw [hsum4, ihk3.1, hBrec k, hper]
          omega
        · intro _
          simpa using hper
  have hmain := (hkeyb n n (le_refl n)).1
  have ha : P17756954554968300579.a n = ∑ j ∈ Finset.range (n + 1), P17756954554968300579.f1 j := by
    simp [P17756954554968300579.a]
  have htarget : A047327 (n + 1) = P5576792846900131779.a n := by
    simp [A047327]
  rw [ha, htarget]
  exact hmain

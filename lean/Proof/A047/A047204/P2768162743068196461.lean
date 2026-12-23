import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n^3)]-1` -/
theorem A047204.P2768162743068196461.correct : A047204.P2768162743068196461.Spec := by
  intro n
  have hf : ∀ j : ℕ, P2768162743068196461.f1 j = if j % 2 = 0 then 4 else 1 := by
    intro j
    simp only [P2768162743068196461.f1, SequenceMachineLib.memo_apply]
    by_cases he : j % 2 = 0
    · rw [if_pos he]
      have hdvd4 : Nat.gcd 4 (j ^ 3) ∣ 4 := Nat.gcd_dvd_left 4 (j ^ 3)
      have hdpos : 0 < Nat.gcd 4 (j ^ 3) := Nat.pos_of_dvd_of_pos hdvd4 (by norm_num)
      have hdle : Nat.gcd 4 (j ^ 3) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
      have h2j : 2 ∣ j := Nat.dvd_of_mod_eq_zero he
      obtain ⟨k, hk⟩ := h2j
      have h4dvd : 4 ∣ j ^ 3 := by
        use 2 * k ^ 3
        rw [hk]
        ring
      have h4gcd : 4 ∣ Nat.gcd 4 (j ^ 3) := Nat.dvd_gcd (by norm_num) h4dvd
      have hge : 4 ≤ Nat.gcd 4 (j ^ 3) := Nat.le_of_dvd hdpos h4gcd
      exact le_antisymm hdle hge
    · rw [if_neg he]
      have hodd : j % 2 = 1 := by omega
      have hmod3 : j ^ 3 % 2 = 1 := by
        have h := Nat.pow_mod j 3 2
        rw [hodd] at h
        simpa using h
      have hdvd4 : Nat.gcd 4 (j ^ 3) ∣ 4 := Nat.gcd_dvd_left 4 (j ^ 3)
      have hdvdj : Nat.gcd 4 (j ^ 3) ∣ j ^ 3 := Nat.gcd_dvd_right 4 (j ^ 3)
      have hdpos : 0 < Nat.gcd 4 (j ^ 3) := Nat.pos_of_dvd_of_pos hdvd4 (by norm_num)
      have hdle : Nat.gcd 4 (j ^ 3) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
      have hcases : Nat.gcd 4 (j ^ 3) = 1 ∨ Nat.gcd 4 (j ^ 3) = 2 ∨
          Nat.gcd 4 (j ^ 3) = 3 ∨ Nat.gcd 4 (j ^ 3) = 4 := by omega
      rcases hcases with h | h | h | h
      · exact h
      · exfalso
        have h2 : 2 ∣ j ^ 3 := by
          rw [← h]
          exact hdvdj
        obtain ⟨k, hk⟩ := h2
        rw [hk] at hmod3
        omega
      · exfalso
        have h3 : 3 ∣ 4 := by
          rw [← h]
          exact hdvd4
        norm_num at h3
      · exfalso
        have h4dvd : 4 ∣ j ^ 3 := by
          rw [← h]
          exact hdvdj
        have h2 : 2 ∣ j ^ 3 := dvd_trans (by norm_num) h4dvd
        obtain ⟨k, hk⟩ := h2
        rw [hk] at hmod3
        omega
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P2768162743068196461.f1 j) =
      3 * (m / 2 + 1) + m + 1 := by
    intro m
    induction m with
    | zero => simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hp : (k + 1) % 2 = 0
      · rw [if_pos hp]
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        rw [hdiv]
        ring
      · rw [if_neg hp]
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hdiv]
        ring
  have hA : ∀ m : ℕ, P2768162743068196461.a m = ((3 * (m / 2 + 1) + m : ℕ) : ℤ) := by
    intro m
    simp only [P2768162743068196461.a, SequenceMachineLib.memo_apply, hsum m]
    push_cast
    ring
  have hb0 : A047204.P10850442423767892952.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [3]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := 0) (by simp)
    simp only [A047204.P10850442423767892952.a]
    rw [h]
    simp
  have hb_succ : ∀ k : ℕ, A047204.P10850442423767892952.a (k + 1) =
      (5 * ((k + 1) + 1) : ℤ) - A047204.P10850442423767892952.a k - 3 := by
    intro k
    have h := SequenceMachineLib.rec_of_le [3]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := k + 1) (by simp)
    simp only [A047204.P10850442423767892952.a]
    rw [h]
    simp
  have hB : ∀ m : ℕ, A047204.P10850442423767892952.a m =
      ((3 * (m / 2 + 1) + m : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      rw [hb0]
      norm_num
    | succ k ih =>
      rw [hb_succ k, ih]
      by_cases hp : (k + 1) % 2 = 0
      · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        have hkrel : k = 2 * (k / 2) + 1 := by omega
        have hkrelZ : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hkrel
        rw [hdiv]
        push_cast
        omega
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        have hkrel : k = 2 * (k / 2) := by omega
        have hkrelZ : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) := by exact_mod_cast hkrel
        rw [hdiv]
        push_cast
        omega
  have hR : A047204 (n + 1) = A047204.P10850442423767892952.a n := by
    simp [A047204]
  rw [hR, hA n, hB n]

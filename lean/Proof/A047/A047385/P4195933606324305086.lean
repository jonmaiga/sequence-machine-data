import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)+2]-2` -/
theorem A047385.P4195933606324305086.correct : A047385.P4195933606324305086.Spec := by
  intro n
  have hf : ∀ j : ℕ, P4195933606324305086.f1 j = if Even j then 4 else 3 := by
    intro j
    simp only [P4195933606324305086.f1, SequenceMachineLib.memo_apply]
    by_cases hj : Even j
    · rw [if_pos hj]
      have hdvd : 2 ∣ j := by
        obtain ⟨k, hk⟩ := hj
        exact ⟨k, by omega⟩
      have hgcd : Nat.gcd 2 j = 2 := by
        have hle : Nat.gcd 2 j ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 j)
        have hne : Nat.gcd 2 j ≠ 0 := by
          intro hzero
          have hd := Nat.gcd_dvd_left 2 j
          rw [hzero] at hd
          simp at hd
        have hdvdgcd : 2 ∣ Nat.gcd 2 j := Nat.dvd_gcd ⟨1, rfl⟩ hdvd
        omega
      rw [hgcd]
    · rw [if_neg hj]
      have hnot : ¬ 2 ∣ j := by
        rintro ⟨k, hk⟩
        apply hj
        exact ⟨k, by omega⟩
      have hle : Nat.gcd 2 j ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 j)
      have hne : Nat.gcd 2 j ≠ 0 := by
        intro hzero
        have hd := Nat.gcd_dvd_left 2 j
        rw [hzero] at hd
        simp at hd
      have hgcd : Nat.gcd 2 j = 1 := by
        have h12 : Nat.gcd 2 j = 1 ∨ Nat.gcd 2 j = 2 := by omega
        rcases h12 with h | h
        · exact h
        · exfalso
          apply hnot
          rw [← h]
          exact Nat.gcd_dvd_right 2 j
      rw [hgcd]
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P4195933606324305086.f1 j) = 4 * (m + 1) - (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp [hf]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf (m + 1)]
      by_cases he : Even (m + 1)
      · rw [if_pos he]
        obtain ⟨k, hk⟩ := he
        omega
      · rw [if_neg he]
        have hmod : (m + 1) % 2 = 1 := by
          have hne0 : (m + 1) % 2 ≠ 0 := by
            intro hm
            apply he
            exact ⟨(m + 1) / 2, by omega⟩
          omega
        omega
  have hfloor : ⌊((n + 1 : ℚ) / 2)⌋ = (((n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hcast : (((((n + 1) / 2 : ℕ) : ℤ) : ℚ)) = (((n + 1) / 2 : ℕ) : ℚ) := by norm_cast
    have hcast2 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by norm_cast
    constructor
    · rw [hcast]
      have hnat : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
      have hq : (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      rw [hcast2] at hq
      linarith
    · rw [hcast]
      have hnat : n + 1 < 2 * ((n + 1) / 2) + 2 := by omega
      have hq : ((n + 1 : ℕ) : ℚ) < (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℚ) + 2 := by exact_mod_cast hnat
      rw [hcast2] at hq
      linarith
  have hle : (n + 1) / 2 ≤ 4 * (n + 1) := by omega
  simp only [P4195933606324305086.a, A047385, A047385.P5979542889575210673.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hsum n, hfloor, Nat.cast_sub hle]
  push_cast
  ring

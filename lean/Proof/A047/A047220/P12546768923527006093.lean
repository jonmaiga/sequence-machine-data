import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lcm(2, 2*n)-ceil(n/3)` -/
theorem A047220.P12546768923527006093.correct : A047220.P12546768923527006093.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hA : ∀ m : ℕ, A047220 (m + 1) = P4379332822883347461.a m := by
      intro m
      simp only [A047220]
      have e : m + 1 - 1 = m := by omega
      rw [e]
    have hf : ∀ m : ℕ, P12546768923527006093.a m = 2 * (m : ℤ) - ⌈(m : ℚ) / 3⌉ := by
      intro m
      have hlcm : Nat.lcm 2 (2 * m) = 2 * m := by
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd_iff.mpr ⟨⟨m, rfl⟩, dvd_rfl⟩
        · exact Nat.dvd_lcm_right 2 (2 * m)
      simp [P12546768923527006093.a, hlcm]
    have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 3⌉ = (((m + 2) / 3 : ℕ) : ℤ) := by
      intro m
      have h1 : 3 * ((m + 2) / 3) ≤ m + 2 := by omega
      have h2 : m ≤ 3 * ((m + 2) / 3) := by omega
      have h1q : (3 : ℚ) * (((m + 2) / 3 : ℕ) : ℚ) ≤ (m : ℚ) + 2 := by
        exact_mod_cast h1
      have h2q : (m : ℚ) ≤ (3 : ℚ) * (((m + 2) / 3 : ℕ) : ℚ) := by
        exact_mod_cast h2
      rw [Int.ceil_eq_iff]
      simp only [Int.cast_natCast]
      constructor <;> linarith
    have hr0 : P4379332822883347461.a 0 = 0 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 0 < ([0, 1, 3, 5] : List ℤ).length by decide)
      exact h
    have hr1 : P4379332822883347461.a 1 = 1 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 1 < ([0, 1, 3, 5] : List ℤ).length by decide)
      exact h
    have hr2 : P4379332822883347461.a 2 = 3 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 2 < ([0, 1, 3, 5] : List ℤ).length by decide)
      exact h
    have hr3 : P4379332822883347461.a 3 = 5 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show 3 < ([0, 1, 3, 5] : List ℤ).length by decide)
      exact h
    by_cases hn : n < 4
    · interval_cases n <;>
        simp only [hf, hceil, hA, hr0, hr1, hr2, hr3] <;> norm_num
    · have hn4 : 4 ≤ n := by omega
      have hi1 : P4379332822883347461.a (n - 1) = P12546768923527006093.a (n - 1) := by
        have h := ih (n - 1) (by omega)
        rw [hA (n - 1)] at h
        exact h.symm
      have hi3 : P4379332822883347461.a (n - 3) = P12546768923527006093.a (n - 3) := by
        have h := ih (n - 3) (by omega)
        rw [hA (n - 3)] at h
        exact h.symm
      have hi4 : P4379332822883347461.a (n - 4) = P12546768923527006093.a (n - 4) := by
        have h := ih (n - 4) (by omega)
        rw [hA (n - 4)] at h
        exact h.symm
      have hrec : P4379332822883347461.a n =
          P4379332822883347461.a (n - 1) + P4379332822883347461.a (n - 3) -
            P4379332822883347461.a (n - 4) := by
        have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ n := by
          have hlen4 : ([0, 1, 3, 5] : List ℤ).length = 4 := rfl
          omega
        simp only [P4379332822883347461.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        show (if n - 1 < n then P4379332822883347461.a (n - 1) else 0) +
            (if n - 3 < n then P4379332822883347461.a (n - 3) else 0) -
            (if n - 4 < n then P4379332822883347461.a (n - 4) else 0) =
          P4379332822883347461.a (n - 1) + P4379332822883347461.a (n - 3) -
            P4379332822883347461.a (n - 4)
        rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
          if_pos (show n - 4 < n by omega)]
      rw [hA n, hrec, hi1, hi3, hi4, hf n, hf (n - 1), hf (n - 3), hf (n - 4),
        hceil n, hceil (n - 1), hceil (n - 3), hceil (n - 4)]
      omega

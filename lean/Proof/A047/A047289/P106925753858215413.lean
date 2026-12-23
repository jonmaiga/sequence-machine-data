import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `5*n-∑[dr(6*n)%5]` -/
theorem A047289.P106925753858215413.correct : A047289.P106925753858215413.Spec := by
  have hper : ∀ m : ℕ, 1 ≤ m → P106925753858215413.f1 (m + 3) = P106925753858215413.f1 m := by
    intro m hm
    have e3 : (6 * ((m + 3 : ℕ) : ℤ)) = (((6 * m + 18 : ℕ) : ℤ)) := by
      push_cast
      ring
    have e0 : (6 * (m : ℤ)) = (((6 * m : ℕ) : ℤ)) := by
      push_cast
      ring
    have hne3 : (((6 * m + 18 : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast (show 6 * m + 18 ≠ 0 by omega)
    have hne0 : (((6 * m : ℕ) : ℤ)) ≠ 0 := by
      exact_mod_cast (show 6 * m ≠ 0 by omega)
    simp only [P106925753858215413.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [e3, e0, if_neg hne3, if_neg hne0]
    simp only [Int.natAbs_natCast]
    have hmod : (6 * m + 18 - 1) % 9 = (6 * m - 1) % 9 := by omega
    rw [hmod]
  have hstep : ∀ k : ℕ, P106925753858215413.a (k + 1) = P106925753858215413.a k + 5 - ((P106925753858215413.f1 (k + 1) : ℕ) : ℤ) := by
    intro k
    have hs : (∑ j ∈ Finset.range (k + 1 + 1), P106925753858215413.f1 j) = (∑ j ∈ Finset.range (k + 1), P106925753858215413.f1 j) + P106925753858215413.f1 (k + 1) := Finset.sum_range_succ _ _
    simp only [P106925753858215413.a, SequenceMachineLib.memo_apply]
    rw [hs]
    push_cast
    ring
  have hf0 : P106925753858215413.f1 0 = 0 := by decide
  have hf1 : P106925753858215413.f1 1 = 1 := by decide
  have hf2 : P106925753858215413.f1 2 = 3 := by decide
  have hf3 : P106925753858215413.f1 3 = 4 := by decide
  have ha0 : P106925753858215413.a 0 = 0 := by norm_num [P106925753858215413.a, SequenceMachineLib.memo_apply, Finset.sum_range_one, hf0]
  have ha1 : P106925753858215413.a 1 = 4 := by
    have h := hstep 0
    simpa [ha0, hf1] using h
  have ha2 : P106925753858215413.a 2 = 6 := by
    have h := hstep 1
    simpa [ha1, hf2] using h
  have ha3 : P106925753858215413.a 3 = 7 := by
    have h := hstep 2
    simpa [ha2, hf3] using h
  have hb0 : A047289.P5125561655512386469.a 0 = 0 := by
    simp only [A047289.P5125561655512386469.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 0 < ([0, 4, 6, 7] : List ℤ).length by norm_num)] <;> first | rfl | decide
  have hb1 : A047289.P5125561655512386469.a 1 = 4 := by
    simp only [A047289.P5125561655512386469.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 1 < ([0, 4, 6, 7] : List ℤ).length by norm_num)] <;> first | rfl | decide
  have hb2 : A047289.P5125561655512386469.a 2 = 6 := by
    simp only [A047289.P5125561655512386469.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 2 < ([0, 4, 6, 7] : List ℤ).length by norm_num)] <;> first | rfl | decide
  have hb3 : A047289.P5125561655512386469.a 3 = 7 := by
    simp only [A047289.P5125561655512386469.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (show 3 < ([0, 4, 6, 7] : List ℤ).length by norm_num)] <;> first | rfl | decide
  have key : ∀ n : ℕ, P106925753858215413.a n = A047289.P5125561655512386469.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [ha0, hb0]
      · rw [ha1, hb1]
      · rw [ha2, hb2]
      · rw [ha3, hb3]
    · have hn4 : 4 ≤ n := by omega
      have ha_rec : P106925753858215413.a n = P106925753858215413.a (n - 1) + P106925753858215413.a (n - 3) - P106925753858215413.a (n - 4) := by
        have h1 := hstep (n - 1)
        have h2 := hstep (n - 4)
        have e1 : n - 1 + 1 = n := by omega
        have e2 : n - 4 + 1 = n - 3 := by omega
        rw [e1] at h1
        rw [e2] at h2
        have hp := hper (n - 3) (by omega)
        have e3 : n - 3 + 3 = n := by omega
        rw [e3] at hp
        rw [hp] at h1
        omega
      have hb_rec : A047289.P5125561655512386469.a n = A047289.P5125561655512386469.a (n - 1) + A047289.P5125561655512386469.a (n - 3) - A047289.P5125561655512386469.a (n - 4) := by
        have hle : ([0, 4, 6, 7] : List ℤ).length ≤ n := by
          simp only [List.length_cons, List.length_nil]
          omega
        simp only [A047289.P5125561655512386469.a]
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
      rw [ha_rec, hb_rec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
  intro n
  have hA : A047289 (n + 1) = A047289.P5125561655512386469.a n := by simp [A047289]
  rw [hA]
  exact key n

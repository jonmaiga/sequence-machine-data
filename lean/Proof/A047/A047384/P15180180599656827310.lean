import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3+floor((n-1)/3)+2*floor((n-3)/3)+4*floor((n+1)/3)` -/
theorem A047384.P15180180599656827310.correct : A047384.P15180180599656827310.Spec := by
  intro n
  have hfloor : ∀ x : ℤ, ⌊(x : ℚ) / 3⌋ = x / 3 := by
    intro x
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · have h1 : 3 * (x / 3) ≤ x := by omega
      have h1q : ((3 * (x / 3) : ℤ) : ℚ) ≤ (x : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      linarith
    · have h2 : x < 3 * (x / 3) + 3 := by omega
      have h2q : (x : ℚ) < ((3 * (x / 3) + 3 : ℤ) : ℚ) := by exact_mod_cast h2
      push_cast at h2q
      linarith
  have hform : ∀ k : ℕ, P15180180599656827310.a k =
      3 + ((k : ℤ) - 1) / 3 + 2 * (((k : ℤ) - 3) / 3) + 4 * (((k : ℤ) + 1) / 3) := by
    intro k
    simp only [P15180180599656827310.a, SequenceMachineLib.memo_apply]
    have e1 : (((k : ℤ) : ℚ) - 1) = ((((k : ℤ) - 1 : ℤ)) : ℚ) := by push_cast; ring
    have e2 : (((k : ℤ) : ℚ) - 3) = ((((k : ℤ) - 3 : ℤ)) : ℚ) := by push_cast; ring
    have e3 : ((k : ℚ) + 1) = ((((k : ℤ) + 1 : ℤ)) : ℚ) := by push_cast; ring
    rw [e1, e2, e3, hfloor ((k : ℤ) - 1), hfloor ((k : ℤ) - 3), hfloor ((k : ℤ) + 1)]
  have hb0 : P10593190463419592005.a 0 = 0 := by
    simpa [P10593190463419592005.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show (0 : ℕ) < ([0, 1, 5, 7] : List ℤ).length by decide)
  have hb1 : P10593190463419592005.a 1 = 1 := by
    simpa [P10593190463419592005.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show (1 : ℕ) < ([0, 1, 5, 7] : List ℤ).length by decide)
  have hb2 : P10593190463419592005.a 2 = 5 := by
    simpa [P10593190463419592005.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show (2 : ℕ) < ([0, 1, 5, 7] : List ℤ).length by decide)
  have hb3 : P10593190463419592005.a 3 = 7 := by
    simpa [P10593190463419592005.a] using
      SequenceMachineLib.rec_of_lt ([0, 1, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
        (show (3 : ℕ) < ([0, 1, 5, 7] : List ℤ).length by decide)
  have key : ∀ m : ℕ, P10593190463419592005.a m = P15180180599656827310.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> simp only [hb0, hb1, hb2, hb3, hform] <;> omega
    · have hb : P10593190463419592005.a m =
          P10593190463419592005.a (m - 1) + P10593190463419592005.a (m - 3) -
            P10593190463419592005.a (m - 4) := by
        have hlen : ([0, 1, 5, 7] : List ℤ).length ≤ m := by
          simp
          omega
        have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
        simpa [P10593190463419592005.a, show m - 1 < m by omega,
          show m - 3 < m by omega, show m - 4 < m by omega] using h
      rw [hb, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega),
        hform m, hform (m - 1), hform (m - 3), hform (m - 4)]
      omega
  rw [← key n]
  simp only [A047384, Nat.add_sub_cancel]

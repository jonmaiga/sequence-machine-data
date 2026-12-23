import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²-char[3*n]]` -/
theorem A047228.P6995186505601463476.correct : A047228.P6995186505601463476.Spec := by
  classical
  set c : ℕ → ℤ := fun k => ((if ∃ j, 3 * j = k then 1 else 0 : ℕ) : ℤ) with hc_def
  have hf1 : ∀ m : ℕ, P6995186505601463476.f1 m = (m : ℤ) ^ 2 - c m := by
    intro m
    show (m : ℤ) ^ 2 - ((if ∃ j, 3 * j = m then 1 else 0 : ℕ) : ℤ) = (m : ℤ) ^ 2 - c m
    simp only [hc_def]
  have hcper : ∀ m : ℕ, c (m + 3) = c m := by
    intro m
    have hiff : (∃ j, 3 * j = m + 3) ↔ (∃ j, 3 * j = m) := by
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | zero => simp at hj
        | succ t => exact ⟨t, by omega⟩
      · rintro ⟨j, hj⟩
        exact ⟨j + 1, by omega⟩
    simp only [hc_def]
    by_cases h : ∃ j, 3 * j = m + 3
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun hm => h (hiff.mpr hm))]
  have hT : ∀ m : ℕ, P6995186505601463476.a m =
      2 * (m : ℤ) + 1 - c (m + 1) + c m := by
    intro m
    show P6995186505601463476.f1 (m + 1) - P6995186505601463476.f1 m = _
    rw [hf1 (m + 1), hf1 m]
    push_cast
    ring
  have hTrec : ∀ m : ℕ, P6995186505601463476.a (m + 4) =
      P6995186505601463476.a (m + 3) + P6995186505601463476.a (m + 1) -
        P6995186505601463476.a m := by
    intro m
    rw [hT (m + 4), hT (m + 3), hT (m + 1), hT m]
    push_cast
    show 2 * ((m : ℤ) + 4) + 1 - c (m + 5) + c (m + 4) =
      (2 * ((m : ℤ) + 3) + 1 - c (m + 4) + c (m + 3)) +
        (2 * ((m : ℤ) + 1) + 1 - c (m + 2) + c (m + 1)) -
        (2 * (m : ℤ) + 1 - c (m + 1) + c m)
    have e5 : c (m + 5) = c (m + 2) := by
      have h := hcper (m + 2)
      rwa [show m + 2 + 3 = m + 5 by omega] at h
    have e4 : c (m + 4) = c (m + 1) := by
      have h := hcper (m + 1)
      rwa [show m + 1 + 3 = m + 4 by omega] at h
    have e3 : c (m + 3) = c m := hcper m
    rw [e5, e4, e3]
    ring
  have hc0 : c 0 = 1 := by
    have hpos : ∃ j, 3 * j = 0 := ⟨0, rfl⟩
    simp [hc_def, hpos]
  have hc1 : c 1 = 0 := by
    have hneg : ¬ ∃ j, 3 * j = 1 := by
      rintro ⟨j, hj⟩
      omega
    simp [hc_def, hneg]
  have hc2 : c 2 = 0 := by
    have hneg : ¬ ∃ j, 3 * j = 2 := by
      rintro ⟨j, hj⟩
      omega
    simp [hc_def, hneg]
  have hc3v : c 3 = 1 := by
    have hpos : ∃ j, 3 * j = 3 := ⟨1, rfl⟩
    simp [hc_def, hpos]
  have hc4 : c 4 = 0 := by
    have hneg : ¬ ∃ j, 3 * j = 4 := by
      rintro ⟨j, hj⟩
      omega
    simp [hc_def, hneg]
  have hR0 : A047228.P104193079783604670.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hR1 : A047228.P104193079783604670.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hR2 : A047228.P104193079783604670.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hR3 : A047228.P104193079783604670.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hRrec : ∀ m : ℕ, A047228.P104193079783604670.a (m + 4) =
      A047228.P104193079783604670.a (m + 3) +
        A047228.P104193079783604670.a (m + 1) -
        A047228.P104193079783604670.a m := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m + 4)
      (by show 4 ≤ m + 4; omega)
    simp only [show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega] at h
    rw [if_pos (show m + 3 < m + 4 by omega),
      if_pos (show m + 1 < m + 4 by omega),
      if_pos (show m < m + 4 by omega)] at h
    exact h
  have hbase : ∀ n : ℕ, n < 4 → P6995186505601463476.a n =
      A047228.P104193079783604670.a n := by
    intro n hn
    interval_cases n
    · rw [hT 0, hR0]
      show 2 * ((0 : ℕ) : ℤ) + 1 - c 1 + c 0 = 2
      rw [hc1, hc0]
      norm_num
    · rw [hT 1, hR1]
      show 2 * ((1 : ℕ) : ℤ) + 1 - c 2 + c 1 = 3
      rw [hc2, hc1]
      norm_num
    · rw [hT 2, hR2]
      show 2 * ((2 : ℕ) : ℤ) + 1 - c 3 + c 2 = 4
      rw [hc3v, hc2]
      norm_num
    · rw [hT 3, hR3]
      show 2 * ((3 : ℕ) : ℤ) + 1 - c 4 + c 3 = 8
      rw [hc4, hc3v]
      norm_num
  have keyB : ∀ bound n : ℕ, n ≤ bound → P6995186505601463476.a n =
      A047228.P104193079783604670.a n := by
    intro bound
    induction bound with
    | zero =>
      intro n hn
      apply hbase
      omega
    | succ bound ih =>
      intro n hn
      by_cases hlt : n < 4
      · exact hbase n hlt
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [hTrec m, hRrec m, ih (m + 3) (by omega), ih (m + 1) (by omega),
          ih m (by omega)]
  have key : ∀ n : ℕ, P6995186505601463476.a n =
      A047228.P104193079783604670.a n := by
    intro n
    exact keyB n n (by omega)
  intro n
  exact key n

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[3-gcd(n, a(n-2))]` with `a(0)=0, a(1)=2` -/
theorem A047371.P14583945828212116516.correct : A047371.P14583945828212116516.Spec := by
  intro n
  have hf0 : P14583945828212116516.f1 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 2] : List ℤ).length := by simp
    simp only [P14583945828212116516.f1]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hf1 : P14583945828212116516.f1 1 = 2 := by
    have hlt : (1 : ℕ) < ([0, 2] : List ℤ).length := by simp
    simp only [P14583945828212116516.f1]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb0 : A047371.P266571998249854504.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 2, 3, 5, 7] : List ℤ).length := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb1 : A047371.P266571998249854504.a 1 = 2 := by
    have hlt : (1 : ℕ) < ([0, 2, 3, 5, 7] : List ℤ).length := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb2 : A047371.P266571998249854504.a 2 = 3 := by
    have hlt : (2 : ℕ) < ([0, 2, 3, 5, 7] : List ℤ).length := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb3 : A047371.P266571998249854504.a 3 = 5 := by
    have hlt : (3 : ℕ) < ([0, 2, 3, 5, 7] : List ℤ).length := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb4 : A047371.P266571998249854504.a 4 = 7 := by
    have hlt : (4 : ℕ) < ([0, 2, 3, 5, 7] : List ℤ).length := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hf_step : ∀ k, P14583945828212116516.f1 (k + 2) =
      3 - (Int.gcd (((k + 2 : ℕ) : ℤ)) (P14583945828212116516.f1 k) : ℤ) := by
    intro k
    have hle : ([0, 2] : List ℤ).length ≤ k + 2 := by simp
    simp only [P14583945828212116516.f1]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp
  have hb_step : ∀ k, A047371.P266571998249854504.a (k + 5) =
      A047371.P266571998249854504.a (k + 4) +
        A047371.P266571998249854504.a (k + 1) -
        A047371.P266571998249854504.a k := by
    intro k
    have hle : ([0, 2, 3, 5, 7] : List ℤ).length ≤ k + 5 := by simp
    simp only [A047371.P266571998249854504.a]
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp
  have hgcd_odd_nat : ∀ m : ℕ, Nat.gcd (2 * m + 1) 2 = 1 := by
    intro m
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
    simp
  have hgcd_even_nat : ∀ m : ℕ, Nat.gcd (2 * m) 2 = 2 := by
    intro m
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
      (Nat.dvd_gcd (dvd_mul_right 2 m) (dvd_refl 2))
  have hgcd_odd_int : ∀ m : ℕ,
      Int.gcd (((2 * m + 1 : ℕ) : ℤ)) (2 : ℤ) = 1 := by
    intro m
    have h := hgcd_odd_nat m
    unfold Int.gcd
    rw [Int.natAbs_natCast]
    exact h
  have hgcd_even_int : ∀ m : ℕ,
      Int.gcd (((2 * m : ℕ) : ℤ)) (2 : ℤ) = 2 := by
    intro m
    have h := hgcd_even_nat m
    unfold Int.gcd
    rw [Int.natAbs_natCast]
    exact h
  have hgcd_one_int : ∀ x : ℤ, Int.gcd x (1 : ℤ) = 1 := by
    intro x
    simp [Int.gcd]
  have hf2 : P14583945828212116516.f1 2 = 1 := by
    have h := hf_step 0
    rw [hf0] at h
    have hg : Int.gcd (((0 + 2 : ℕ) : ℤ)) (0 : ℤ) = 2 := by
      norm_num [Int.gcd]
    rw [hg] at h
    norm_num at h
    simpa using h
  have hf3 : P14583945828212116516.f1 3 = 2 := by
    have h := hf_step 1
    rw [hf1] at h
    have hg : Int.gcd (((1 + 2 : ℕ) : ℤ)) (2 : ℤ) = 1 := by
      norm_num [Int.gcd]
    rw [hg] at h
    norm_num at h
    simpa using h
  have hf4 : P14583945828212116516.f1 4 = 2 := by
    have h := hf_step 2
    rw [hf2] at h
    have hg : Int.gcd (((2 + 2 : ℕ) : ℤ)) (1 : ℤ) = 1 := by
      simp [Int.gcd]
    rw [hg] at h
    norm_num at h
    simpa using h
  have hf_block : ∀ k,
      P14583945828212116516.f1 (4 * k + 1) = 2 ∧
      P14583945828212116516.f1 (4 * k + 2) = 1 ∧
      P14583945828212116516.f1 (4 * k + 3) = 2 ∧
      P14583945828212116516.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hf1, hf2, hf3, hf4]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have hf5 : P14583945828212116516.f1 (4 * k + 5) = 2 := by
        have h := hf_step (4 * k + 3)
        rw [ih3] at h
        have hg : Int.gcd (((4 * k + 3) + 2 : ℕ) : ℤ) (2 : ℤ) = 1 := by
          have e : (((4 * k + 3) + 2 : ℕ) : ℤ) =
              (((2 * (2 * k + 2) + 1 : ℕ)) : ℤ) := by
            push_cast
            ring
          rw [e]
          exact hgcd_odd_int (2 * k + 2)
        rw [hg] at h
        have eidx : 4 * k + 3 + 2 = 4 * k + 5 := by ring
        rw [eidx] at h
        norm_num at h
        simpa using h
      have hf6 : P14583945828212116516.f1 (4 * k + 6) = 1 := by
        have h := hf_step (4 * k + 4)
        rw [ih4] at h
        have hg : Int.gcd (((4 * k + 4) + 2 : ℕ) : ℤ) (2 : ℤ) = 2 := by
          have e : (((4 * k + 4) + 2 : ℕ) : ℤ) =
              (((2 * (2 * k + 3) : ℕ)) : ℤ) := by
            push_cast
            ring
          rw [e]
          exact hgcd_even_int (2 * k + 3)
        rw [hg] at h
        have eidx : 4 * k + 4 + 2 = 4 * k + 6 := by ring
        rw [eidx] at h
        norm_num at h
        simpa using h
      have hf7 : P14583945828212116516.f1 (4 * k + 7) = 2 := by
        have h := hf_step (4 * k + 5)
        rw [hf5] at h
        have hg : Int.gcd (((4 * k + 5) + 2 : ℕ) : ℤ) (2 : ℤ) = 1 := by
          have e : (((4 * k + 5) + 2 : ℕ) : ℤ) =
              (((2 * (2 * k + 3) + 1 : ℕ)) : ℤ) := by
            push_cast
            ring
          rw [e]
          exact hgcd_odd_int (2 * k + 3)
        rw [hg] at h
        have eidx : 4 * k + 5 + 2 = 4 * k + 7 := by ring
        rw [eidx] at h
        norm_num at h
        simpa using h
      have hf8 : P14583945828212116516.f1 (4 * k + 8) = 2 := by
        have h := hf_step (4 * k + 6)
        rw [hf6] at h
        have hg : Int.gcd (((4 * k + 6) + 2 : ℕ) : ℤ) (1 : ℤ) = 1 :=
          hgcd_one_int _
        rw [hg] at h
        have eidx : 4 * k + 6 + 2 = 4 * k + 8 := by ring
        rw [eidx] at h
        norm_num at h
        simpa using h
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [e]
        exact hf5
      · have e : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        rw [e]
        exact hf6
      · have e : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        rw [e]
        exact hf7
      · have e : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
        rw [e]
        exact hf8
  have hb_block_diff : ∀ k,
      A047371.P266571998249854504.a (4 * k + 1) =
        A047371.P266571998249854504.a (4 * k) + 2 ∧
      A047371.P266571998249854504.a (4 * k + 2) =
        A047371.P266571998249854504.a (4 * k + 1) + 1 ∧
      A047371.P266571998249854504.a (4 * k + 3) =
        A047371.P266571998249854504.a (4 * k + 2) + 2 ∧
      A047371.P266571998249854504.a (4 * k + 4) =
        A047371.P266571998249854504.a (4 * k + 3) + 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hb0, hb1, hb2, hb3, hb4]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have hb5 : A047371.P266571998249854504.a (4 * k + 5) =
          A047371.P266571998249854504.a (4 * k + 4) + 2 := by
        have h := hb_step (4 * k)
        rw [ih1] at h
        linarith
      have hb6 : A047371.P266571998249854504.a (4 * k + 6) =
          A047371.P266571998249854504.a (4 * k + 5) + 1 := by
        have h := hb_step (4 * k + 1)
        have e1 : (4 * k + 1) + 5 = 4 * k + 6 := by ring
        have e2 : (4 * k + 1) + 4 = 4 * k + 5 := by ring
        have e3 : (4 * k + 1) + 1 = 4 * k + 2 := by ring
        rw [e1, e2, e3] at h
        rw [ih2] at h
        linarith
      have hb7 : A047371.P266571998249854504.a (4 * k + 7) =
          A047371.P266571998249854504.a (4 * k + 6) + 2 := by
        have h := hb_step (4 * k + 2)
        have e1 : (4 * k + 2) + 5 = 4 * k + 7 := by ring
        have e2 : (4 * k + 2) + 4 = 4 * k + 6 := by ring
        have e3 : (4 * k + 2) + 1 = 4 * k + 3 := by ring
        rw [e1, e2, e3] at h
        rw [ih3] at h
        linarith
      have hb8 : A047371.P266571998249854504.a (4 * k + 8) =
          A047371.P266571998249854504.a (4 * k + 7) + 2 := by
        have h := hb_step (4 * k + 3)
        have e1 : (4 * k + 3) + 5 = 4 * k + 8 := by ring
        have e2 : (4 * k + 3) + 4 = 4 * k + 7 := by ring
        have e3 : (4 * k + 3) + 1 = 4 * k + 4 := by ring
        rw [e1, e2, e3] at h
        rw [ih4] at h
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        have e0 : 4 * (k + 1) = 4 * k + 4 := by ring
        rw [e, e0]
        exact hb5
      · have e : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        have e1 : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [e, e1]
        exact hb6
      · have e : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        have e2 : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        rw [e, e2]
        exact hb7
      · have e : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
        have e3 : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        rw [e, e3]
        exact hb8
  have ha0 : P14583945828212116516.a 0 = 0 := by
    simp only [P14583945828212116516.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have ha_step : ∀ t, P14583945828212116516.a (t + 1) =
      P14583945828212116516.a t + P14583945828212116516.f1 (t + 1) := by
    intro t
    simp only [P14583945828212116516.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have ha1 : P14583945828212116516.a 1 = 2 := by
    have h := ha_step 0
    simp [ha0, hf1] at h
    simpa using h
  have ha2 : P14583945828212116516.a 2 = 3 := by
    have h := ha_step 1
    norm_num [ha1, hf2] at h
    simpa using h
  have ha3 : P14583945828212116516.a 3 = 5 := by
    have h := ha_step 2
    norm_num [ha2, hf3] at h
    simpa using h
  have hmain_block : ∀ k,
      P14583945828212116516.a (4 * k) =
        A047371.P266571998249854504.a (4 * k) ∧
      P14583945828212116516.a (4 * k + 1) =
        A047371.P266571998249854504.a (4 * k + 1) ∧
      P14583945828212116516.a (4 * k + 2) =
        A047371.P266571998249854504.a (4 * k + 2) ∧
      P14583945828212116516.a (4 * k + 3) =
        A047371.P266571998249854504.a (4 * k + 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have hfk := hf_block k
      obtain ⟨hfk1, hfk2, hfk3, hfk4⟩ := hfk
      have hbk := hb_block_diff k
      obtain ⟨hbk1, hbk2, hbk3, hbk4⟩ := hbk
      have hfn := hf_block (k + 1)
      obtain ⟨hf5n, hf6n, hf7n, hf8n⟩ := hfn
      have hbn := hb_block_diff (k + 1)
      obtain ⟨hb5n, hb6n, hb7n, hb8n⟩ := hbn
      have e4 : 4 * (k + 1) = 4 * k + 4 := by ring
      have e5 : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
      have e6 : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
      have e7 : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
      have e8 : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
      rw [e5] at hf5n
      rw [e6] at hf6n
      rw [e7] at hf7n
      rw [e8] at hf8n
      rw [e5, e4] at hb5n
      rw [e6, e5] at hb6n
      rw [e7, e6] at hb7n
      rw [e8, e7] at hb8n
      have hp4 : P14583945828212116516.a (4 * k + 4) =
          A047371.P266571998249854504.a (4 * k + 4) := by
        have s := ha_step (4 * k + 3)
        have e : 4 * k + 3 + 1 = 4 * k + 4 := by ring
        rw [e] at s
        linarith [s, ih3, hfk4, hbk4]
      have hp5 : P14583945828212116516.a (4 * k + 5) =
          A047371.P266571998249854504.a (4 * k + 5) := by
        have s := ha_step (4 * k + 4)
        have e : 4 * k + 4 + 1 = 4 * k + 5 := by ring
        rw [e] at s
        linarith [s, hp4, hf5n, hb5n]
      have hp6 : P14583945828212116516.a (4 * k + 6) =
          A047371.P266571998249854504.a (4 * k + 6) := by
        have s := ha_step (4 * k + 5)
        have e : 4 * k + 5 + 1 = 4 * k + 6 := by ring
        rw [e] at s
        linarith [s, hp5, hf6n, hb6n]
      have hp7 : P14583945828212116516.a (4 * k + 7) =
          A047371.P266571998249854504.a (4 * k + 7) := by
        have s := ha_step (4 * k + 6)
        have e : 4 * k + 6 + 1 = 4 * k + 7 := by ring
        rw [e] at s
        linarith [s, hp6, hf7n, hb7n]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e4]
        exact hp4
      · rw [e5]
        exact hp5
      · rw [e6]
        exact hp6
      · rw [e7]
        exact hp7
  have hmain : ∀ m, P14583945828212116516.a m =
      A047371.P266571998249854504.a m := by
    intro m
    obtain ⟨k, r, hr, hm⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r := by
      refine ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.mod_add_div m 4
      omega
    have hblock := hmain_block k
    obtain ⟨h0, h1, h2, h3⟩ := hblock
    have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr4 with rfl | rfl | rfl | rfl
    · rw [hm]
      simpa using h0
    · rw [hm]
      exact h1
    · rw [hm]
      exact h2
    · rw [hm]
      exact h3
  have h := hmain n
  simpa [A047371] using h

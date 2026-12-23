import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*(n+1)/2-1-sin(π*(n+1)/2)/2` -/
theorem A047262.P16083484708316510285.correct : A047262.P16083484708316510285.Spec := by
  have hrec : ∀ m : ℕ, 4 ≤ m →
        A047262.P17301446676815896594.a m =
          A047262.P17301446676815896594.a (m - 4) + 6 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℕ)
      ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := m)
      (by have hlen : ([0, 2, 4, 5] : List ℕ).length = 4 := rfl; omega)
    have hlt : m - 4 < m := by omega
    simpa [A047262.P17301446676815896594.a, hlt] using h
  have hb0 : A047262.P17301446676815896594.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ)
      ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 0)
      (by have hlen : ([0, 2, 4, 5] : List ℕ).length = 4 := rfl; omega)
    simpa [A047262.P17301446676815896594.a] using h
  have hb1 : A047262.P17301446676815896594.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ)
      ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 1)
      (by have hlen : ([0, 2, 4, 5] : List ℕ).length = 4 := rfl; omega)
    simpa [A047262.P17301446676815896594.a] using h
  have hb2 : A047262.P17301446676815896594.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ)
      ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 2)
      (by have hlen : ([0, 2, 4, 5] : List ℕ).length = 4 := rfl; omega)
    simpa [A047262.P17301446676815896594.a] using h
  have hb3 : A047262.P17301446676815896594.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ)
      ([0, 2, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (n := 3)
      (by have hlen : ([0, 2, 4, 5] : List ℕ).length = 4 := rfl; omega)
    simpa [A047262.P17301446676815896594.a] using h
  have hclosed : ∀ k : ℕ,
      A047262.P17301446676815896594.a (4 * k) = 6 * k ∧
      A047262.P17301446676815896594.a (4 * k + 1) = 6 * k + 2 ∧
      A047262.P17301446676815896594.a (4 * k + 2) = 6 * k + 4 ∧
      A047262.P17301446676815896594.a (4 * k + 3) = 6 * k + 5 := by
    intro k
    induction k with
    | zero =>
      simp [hb0, hb1, hb2, hb3]
    | succ k ih =>
      obtain ⟨i0, i1, i2, i3⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · show A047262.P17301446676815896594.a (4 * (k + 1)) = 6 * (k + 1)
        have h := hrec (4 * (k + 1)) (by omega)
        have e : 4 * (k + 1) - 4 = 4 * k := by omega
        rw [e, i0] at h
        rw [h]
        ring
      · show A047262.P17301446676815896594.a (4 * (k + 1) + 1) = 6 * (k + 1) + 2
        have h := hrec (4 * (k + 1) + 1) (by omega)
        have e : 4 * (k + 1) + 1 - 4 = 4 * k + 1 := by omega
        rw [e, i1] at h
        rw [h]
        ring
      · show A047262.P17301446676815896594.a (4 * (k + 1) + 2) = 6 * (k + 1) + 4
        have h := hrec (4 * (k + 1) + 2) (by omega)
        have e : 4 * (k + 1) + 2 - 4 = 4 * k + 2 := by omega
        rw [e, i2] at h
        rw [h]
        ring
      · show A047262.P17301446676815896594.a (4 * (k + 1) + 3) = 6 * (k + 1) + 5
        have h := hrec (4 * (k + 1) + 3) (by omega)
        have e : 4 * (k + 1) + 3 - 4 = 4 * k + 3 := by omega
        rw [e, i3] at h
        rw [h]
        ring
  have hA : ∀ m : ℕ, (A047262 (m + 1) : ℝ) =
      (A047262.P17301446676815896594.a m : ℝ) := by
    intro m
    simp [A047262]
  have hper : ∀ (k : ℕ) (x : ℝ), Real.sin (2 * (k : ℝ) * Real.pi + x) = Real.sin x := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      push_cast
      have e : 2 * ((k : ℝ) + 1) * Real.pi + x =
          (2 * (k : ℝ) * Real.pi + x) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
  have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
    rw [Real.sin_add, Real.sin_pi, Real.sin_pi_div_two, Real.cos_pi, Real.cos_pi_div_two]
    simp
  have hs2pi : Real.sin (2 * Real.pi) = 0 := by
    have e : 2 * Real.pi = Real.pi + Real.pi := by ring
    rw [e, Real.sin_add, Real.sin_pi, Real.cos_pi]
    simp
  intro n
  obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := by
    refine ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), ?_⟩
    omega
  obtain ⟨c0, c1, c2, c3⟩ := hclosed k
  rw [hn]
  interval_cases r
  · simp only [P16083484708316510285.a, SequenceMachineLib.memo_apply, add_zero]
    rw [hA, c0]
    push_cast
    have harg : Real.pi * (4 * (k : ℝ) + 1) / 2 =
        2 * (k : ℝ) * Real.pi + Real.pi / 2 := by ring
    rw [harg, hper, Real.sin_pi_div_two]
    ring
  · simp only [P16083484708316510285.a, SequenceMachineLib.memo_apply]
    rw [hA, c1]
    push_cast
    have harg : Real.pi * (4 * (k : ℝ) + 1 + 1) / 2 =
        2 * (k : ℝ) * Real.pi + Real.pi := by ring
    rw [harg, hper, Real.sin_pi]
    ring
  · simp only [P16083484708316510285.a, SequenceMachineLib.memo_apply]
    rw [hA, c2]
    push_cast
    have harg : Real.pi * (4 * (k : ℝ) + 2 + 1) / 2 =
        2 * (k : ℝ) * Real.pi + (Real.pi + Real.pi / 2) := by ring
    rw [harg, hper, hs]
    ring
  · simp only [P16083484708316510285.a, SequenceMachineLib.memo_apply]
    rw [hA, c3]
    push_cast
    have harg : Real.pi * (4 * (k : ℝ) + 3 + 1) / 2 =
        2 * (k : ℝ) * Real.pi + 2 * Real.pi := by ring
    rw [harg, hper, hs2pi]
    ring

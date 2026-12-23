import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-a(n-1)*a(n-2)]` with `a(0)=0, a(1)=1, a(2)=1` -/
theorem A047354.P6128906517835857597.correct : A047354.P6128906517835857597.Spec := by
  intro n
  have hf0 : P6128906517835857597.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 0) (by norm_num)
    simpa [P6128906517835857597.f1] using h
  have hf1 : P6128906517835857597.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 1) (by norm_num)
    simpa [P6128906517835857597.f1] using h
  have hf2 : P6128906517835857597.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := 2) (by norm_num)
    simpa [P6128906517835857597.f1] using h
  have hf_rec : ∀ m, 3 ≤ m →
      P6128906517835857597.f1 m =
        6 - P6128906517835857597.f1 (m - 1) * P6128906517835857597.f1 (m - 2) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1] : List ℤ)
      (fun n f1 => 6 - f1 (n - 1) * f1 (n - 2)) (n := m) (by simpa using hm)
    have e1 : m - 1 < m := by omega
    have e2 : m - 2 < m := by omega
    simpa [P6128906517835857597.f1, e1, e2] using h
  have hf3 : P6128906517835857597.f1 3 = 5 := by
    have h := hf_rec 3 (by norm_num)
    simpa [hf1, hf2] using h
  have hf_triple : ∀ q, P6128906517835857597.f1 (3 * q + 1) = 1 ∧
      P6128906517835857597.f1 (3 * q + 2) = 1 ∧
      P6128906517835857597.f1 (3 * q + 3) = 5 := by
    intro q
    induction q with
    | zero => simp [hf1, hf2, hf3]
    | succ q ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      have h4 : P6128906517835857597.f1 (3 * q + 4) = 1 := by
        have h := hf_rec (3 * q + 4) (by omega)
        rw [show 3 * q + 4 - 1 = 3 * q + 3 by omega,
          show 3 * q + 4 - 2 = 3 * q + 2 by omega, ih3, ih2] at h
        simpa using h
      have h5 : P6128906517835857597.f1 (3 * q + 5) = 1 := by
        have h := hf_rec (3 * q + 5) (by omega)
        rw [show 3 * q + 5 - 1 = 3 * q + 4 by omega,
          show 3 * q + 5 - 2 = 3 * q + 3 by omega, h4, ih3] at h
        simpa using h
      have h6 : P6128906517835857597.f1 (3 * q + 6) = 5 := by
        have h := hf_rec (3 * q + 6) (by omega)
        rw [show 3 * q + 6 - 1 = 3 * q + 5 by omega,
          show 3 * q + 6 - 2 = 3 * q + 4 by omega, h5, h4] at h
        simpa using h
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (q + 1) + 1 = 3 * q + 4 by ring]; exact h4
      · rw [show 3 * (q + 1) + 2 = 3 * q + 5 by ring]; exact h5
      · rw [show 3 * (q + 1) + 3 = 3 * q + 6 by ring]; exact h6
  have ha_succ : ∀ m, P6128906517835857597.a (m + 1) =
      P6128906517835857597.a m + P6128906517835857597.f1 (m + 1) := by
    intro m
    simp only [P6128906517835857597.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P6128906517835857597.a 0 = 0 := by
    simp [P6128906517835857597.a, hf0]
  have ha1 : P6128906517835857597.a 1 = 1 := by
    have h := ha_succ 0
    simpa [ha0, hf1] using h
  have ha2 : P6128906517835857597.a 2 = 2 := by
    have h := ha_succ 1
    simpa [ha1, hf2] using h
  have ha_triple : ∀ q, P6128906517835857597.a (3 * q) = 7 * (q : ℤ) ∧
      P6128906517835857597.a (3 * q + 1) = 7 * (q : ℤ) + 1 ∧
      P6128906517835857597.a (3 * q + 2) = 7 * (q : ℤ) + 2 := by
    intro q
    induction q with
    | zero => simp [ha0, ha1, ha2]
    | succ q ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      obtain ⟨hfq1, hfq2, hfq3⟩ := hf_triple q
      have hn := hf_triple (q + 1)
      have hf4 : P6128906517835857597.f1 (3 * q + 4) = 1 := by
        have h := hn.1
        rw [show 3 * (q + 1) + 1 = 3 * q + 4 by ring] at h
        exact h
      have hf5 : P6128906517835857597.f1 (3 * q + 5) = 1 := by
        have h := hn.2.1
        rw [show 3 * (q + 1) + 2 = 3 * q + 5 by ring] at h
        exact h
      have ha3 : P6128906517835857597.a (3 * q + 3) = 7 * (q : ℤ) + 7 := by
        have h := ha_succ (3 * q + 2)
        rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, ih3, hfq3] at h
        rw [h]; ring
      have ha4 : P6128906517835857597.a (3 * q + 4) = 7 * (q : ℤ) + 8 := by
        have h := ha_succ (3 * q + 3)
        rw [show 3 * q + 3 + 1 = 3 * q + 4 by ring, ha3, hf4] at h
        rw [h]; ring
      have ha5 : P6128906517835857597.a (3 * q + 5) = 7 * (q : ℤ) + 9 := by
        have h := ha_succ (3 * q + 4)
        rw [show 3 * q + 4 + 1 = 3 * q + 5 by ring, ha4, hf5] at h
        rw [h]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (q + 1) = 3 * q + 3 by ring, ha3]; push_cast; ring
      · rw [show 3 * (q + 1) + 1 = 3 * q + 4 by ring, ha4]; push_cast; ring
      · rw [show 3 * (q + 1) + 2 = 3 * q + 5 by ring, ha5]; push_cast; ring
  have hcos_nat : ∀ (q : ℕ) (x : ℝ),
      Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      have e : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_nat : ∀ (q : ℕ) (x : ℝ),
      Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      have e : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [e, Real.sin_add_two_pi, ih]
  have hround_int : ∀ k : ℤ, 0 ≤ k →
      SequenceMachineLib.roundAway (k : ℝ) = k := by
    intro k hk
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h3 : (2 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
    rw [h3, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 :=
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hp : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) =
            (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
        _ = 3 / 4 := by rw [hs3]
    rw [hp]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h3 : (2 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
    rw [h3, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hrep : (∃ q, n = 3 * q) ∨ (∃ q, n = 3 * q + 1) ∨ (∃ q, n = 3 * q + 2) := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have h := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hmod with h | h | h
    · exact Or.inl ⟨n / 3, by omega⟩
    · exact Or.inr (Or.inl ⟨n / 3, by omega⟩)
    · exact Or.inr (Or.inr ⟨n / 3, by omega⟩)
  rcases hrep with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have ha := (ha_triple q).1
    have hcosv : Real.cos ((2 * (3 * q + 1) : ℝ) * Real.pi / 3) = -1 / 2 := by
      have e : ((2 * (3 * q + 1) : ℝ) * Real.pi / 3) =
          2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_nat, hcos23]
    have hsinv : Real.sin ((2 * (3 * q + 1) : ℝ) * Real.pi / 3) =
        Real.sqrt 3 / 2 := by
      have e : ((2 * (3 * q + 1) : ℝ) * Real.pi / 3) =
          2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_nat, hsin23]
    have hs : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      calc 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
            2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
        _ = 6 := by norm_num [h]
    have hval : A047354.P2490861339891534541.a (3 * q) =
        ((7 * (q : ℤ) : ℤ) : ℝ) := by
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcosv, hsinv, hs]
      push_cast
      ring
    rw [ha]
    simp only [A047354]
    rw [show 3 * q + 1 - 1 = 3 * q by omega, hval,
      hround_int (7 * (q : ℤ)) (by positivity)]
  · have ha := (ha_triple q).2.1
    have hcosv : Real.cos ((2 * ((3 * q + 1) + 1) : ℝ) * Real.pi / 3) = -1 / 2 := by
      have e : ((2 * ((3 * q + 1) + 1) : ℝ) * Real.pi / 3) =
          -(2 * Real.pi / 3) + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [e, hcos_nat, Real.cos_neg, hcos23]
    have hsinv : Real.sin ((2 * ((3 * q + 1) + 1) : ℝ) * Real.pi / 3) =
        -(Real.sqrt 3 / 2) := by
      have e : ((2 * ((3 * q + 1) + 1) : ℝ) * Real.pi / 3) =
          -(2 * Real.pi / 3) + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [e, hsin_nat, Real.sin_neg, hsin23]
    have hs : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      calc 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
            -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
        _ = -6 := by norm_num [h]
    have hval : A047354.P2490861339891534541.a (3 * q + 1) =
        ((7 * (q : ℤ) + 1 : ℤ) : ℝ) := by
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcosv, hsinv, hs]
      push_cast
      ring
    rw [ha]
    simp only [A047354]
    rw [show 3 * q + 1 + 1 - 1 = 3 * q + 1 by omega, hval,
      hround_int (7 * (q : ℤ) + 1) (by positivity)]
  · have ha := (ha_triple q).2.2
    have hcosv : Real.cos ((2 * (3 * q + 2 + 1) : ℝ) * Real.pi / 3) = 1 := by
      have e : ((2 * (3 * q + 2 + 1) : ℝ) * Real.pi / 3) =
          0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_nat]; simp
    have hsinv : Real.sin ((2 * (3 * q + 2 + 1) : ℝ) * Real.pi / 3) = 0 := by
      have e : ((2 * (3 * q + 2 + 1) : ℝ) * Real.pi / 3) =
          0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_nat]; simp
    have hval : A047354.P2490861339891534541.a (3 * q + 2) =
        ((7 * (q : ℤ) + 2 : ℤ) : ℝ) := by
      simp only [A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcosv, hsinv]
      push_cast
      ring
    rw [ha]
    simp only [A047354]
    rw [show 3 * q + 2 + 1 - 1 = 3 * q + 2 by omega, hval,
      hround_int (7 * (q : ℤ) + 2) (by positivity)]

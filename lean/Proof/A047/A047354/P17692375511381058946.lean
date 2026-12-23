import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047354.P17692375511381058946.correct : A047354.P17692375511381058946.Spec := by
  intro n
  have hf0 : P17692375511381058946.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P17692375511381058946.f1] using h
  have hf1 : P17692375511381058946.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P17692375511381058946.f1] using h
  have hf2 : P17692375511381058946.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P17692375511381058946.f1] using h
  have hf3 : P17692375511381058946.f1 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P17692375511381058946.f1] using h
  have hrec : ∀ n, 4 ≤ n →
      P17692375511381058946.f1 n =
        P17692375511381058946.f1 (n - 3) ^ P17692375511381058946.f1 (n - 1) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := n) (by simpa using hn)
    have h1 : n - 3 < n := by omega
    have h2 : n - 1 < n := by omega
    simpa [P17692375511381058946.f1, h1, h2] using h
  have hf_triple : ∀ k,
      P17692375511381058946.f1 (3 * k + 1) = 1 ∧
      P17692375511381058946.f1 (3 * k + 2) = 1 ∧
      P17692375511381058946.f1 (3 * k + 3) = 5 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hf1, by simpa using hf2, by simpa using hf3⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      have h4 : P17692375511381058946.f1 (3 * (k + 1) + 1) = 1 := by
        rw [hrec (3 * (k + 1) + 1) (by omega),
          show 3 * (k + 1) + 1 - 3 = 3 * k + 1 by omega,
          show 3 * (k + 1) + 1 - 1 = 3 * k + 3 by omega, ih1, ih3]
        norm_num
      have h5 : P17692375511381058946.f1 (3 * (k + 1) + 2) = 1 := by
        rw [hrec (3 * (k + 1) + 2) (by omega),
          show 3 * (k + 1) + 2 - 3 = 3 * k + 2 by omega,
          show 3 * (k + 1) + 2 - 1 = 3 * (k + 1) + 1 by omega, ih2, h4]
        norm_num
      have h6 : P17692375511381058946.f1 (3 * (k + 1) + 3) = 5 := by
        rw [hrec (3 * (k + 1) + 3) (by omega),
          show 3 * (k + 1) + 3 - 3 = 3 * k + 3 by omega,
          show 3 * (k + 1) + 3 - 1 = 3 * (k + 1) + 2 by omega, ih3, h5]
        norm_num
      exact ⟨h4, h5, h6⟩
  have hsum_triple : ∀ k,
      (∑ j ∈ Finset.range (3 * k + 1), P17692375511381058946.f1 j = 7 * k) ∧
      (∑ j ∈ Finset.range (3 * k + 2), P17692375511381058946.f1 j = 7 * k + 1) ∧
      (∑ j ∈ Finset.range (3 * k + 3), P17692375511381058946.f1 j = 7 * k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hf_k := hf_triple k
      have hf_s := hf_triple (k + 1)
      have hs1 : ∑ j ∈ Finset.range (3 * (k + 1) + 1),
          P17692375511381058946.f1 j = 7 * (k + 1) := by
        have e : 3 * (k + 1) + 1 = (3 * k + 3) + 1 := by ring
        rw [e, Finset.sum_range_succ, ih2, hf_k.2.2]
        ring
      have hs2 : ∑ j ∈ Finset.range (3 * (k + 1) + 2),
          P17692375511381058946.f1 j = 7 * (k + 1) + 1 := by
        have e : 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 := by ring
        rw [e, Finset.sum_range_succ, hs1, hf_s.1]
      have hs3 : ∑ j ∈ Finset.range (3 * (k + 1) + 3),
          P17692375511381058946.f1 j = 7 * (k + 1) + 2 := by
        have e : 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 := by ring
        rw [e, Finset.sum_range_succ, hs2, hf_s.2.1]
      exact ⟨hs1, hs2, hs3⟩
  have ha0 : ∀ k, P17692375511381058946.a (3 * k) = 7 * k := by
    intro k
    simpa [P17692375511381058946.a] using (hsum_triple k).1
  have ha1 : ∀ k, P17692375511381058946.a (3 * k + 1) = 7 * k + 1 := by
    intro k
    have e : 3 * k + 1 + 1 = 3 * k + 2 := by ring
    simp only [P17692375511381058946.a, SequenceMachineLib.memo_apply, e]
    exact (hsum_triple k).2.1
  have ha2 : ∀ k, P17692375511381058946.a (3 * k + 2) = 7 * k + 2 := by
    intro k
    have e : 3 * k + 2 + 1 = 3 * k + 3 := by ring
    simp only [P17692375511381058946.a, SequenceMachineLib.memo_apply, e]
    exact (hsum_triple k).2.2
  have hcos_per : ∀ (x : ℝ) (k : ℕ),
      Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.cast_add, Nat.cast_one]
      have e : x + ((k : ℝ) + 1) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (x : ℝ) (k : ℕ),
      Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.cast_add, Nat.cast_one]
      have e : x + ((k : ℝ) + 1) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
  have hsqrt_mul : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hterm_pos : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    linear_combination 2 * hsqrt_mul
  have hterm_neg : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    linear_combination -2 * hsqrt_mul
  have hcos43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hround : ∀ m : ℤ, 0 ≤ m →
      SequenceMachineLib.roundAway (m : ℝ) = m := by
    intro m hm
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast hm), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hR0 : ∀ k, A047354 (3 * k + 1) = 7 * (k : ℤ) := by
    intro k
    have hm : 3 * k + 1 - 1 = 3 * k := by omega
    have hcos : Real.cos (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
      have e : 2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_per, hcos23]
    have hsin : Real.sin (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) =
        Real.sqrt 3 / 2 := by
      have e : 2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3 =
          2 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_per, hsin23]
    simp only [A047354, A047354.P2490861339891534541.a,
      SequenceMachineLib.memo_apply, hm]
    rw [← hround (7 * (k : ℤ)) (by positivity)]
    congr 1
    rw [hcos, hsin, hterm_pos]
    push_cast
    ring
  have hR1 : ∀ k, A047354 (3 * k + 1 + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    have hm : 3 * k + 1 + 1 - 1 = 3 * k + 1 := by omega
    have hcos : Real.cos (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
      have e : 2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          4 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_per, hcos43]
    have hsin : Real.sin (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) =
        -(Real.sqrt 3 / 2) := by
      have e : 2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          4 * Real.pi / 3 + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_per, hsin43]
    simp only [A047354, A047354.P2490861339891534541.a,
      SequenceMachineLib.memo_apply, hm]
    rw [← hround (7 * (k : ℤ) + 1) (by positivity)]
    congr 1
    rw [hcos, hsin, hterm_neg]
    push_cast
    ring
  have hR2 : ∀ k, A047354 (3 * k + 2 + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    have hm : 3 * k + 2 + 1 - 1 = 3 * k + 2 := by omega
    have hcos : Real.cos (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
      have e : 2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hcos_per]
      simp
    have hsin : Real.sin (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
      have e : 2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
          0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [e, hsin_per]
      simp
    simp only [A047354, A047354.P2490861339891534541.a,
      SequenceMachineLib.memo_apply, hm]
    rw [← hround (7 * (k : ℤ) + 2) (by positivity)]
    congr 1
    rw [hcos, hsin]
    push_cast
    ring
  by_cases hmod0 : n % 3 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k :=
      ⟨n / 3, by have hdm := Nat.mod_add_div n 3; omega⟩
    subst hk
    rw [ha0 k, hR0 k]
    simp
  · by_cases hmod1 : n % 3 = 1
    · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 :=
        ⟨n / 3, by have hdm := Nat.mod_add_div n 3; omega⟩
      subst hk
      rw [ha1 k, hR1 k]
      simp
    · have hmod2 : n % 3 = 2 := by
        have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
        omega
      obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 :=
        ⟨n / 3, by have hdm := Nat.mod_add_div n 3; omega⟩
      subst hk
      rw [ha2 k, hR2 k]
      simp

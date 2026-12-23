import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%6]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047354.P12147381319459983172.correct : A047354.P12147381319459983172.Spec := by
  have hf0 : P12147381319459983172.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 5] (fun n f1 => f1 (n - 3) % 6) (n := 0) (by simp)
    simpa [P12147381319459983172.f1] using h
  have hf1 : P12147381319459983172.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 5] (fun n f1 => f1 (n - 3) % 6) (n := 1) (by simp)
    simpa [P12147381319459983172.f1] using h
  have hf2 : P12147381319459983172.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 5] (fun n f1 => f1 (n - 3) % 6) (n := 2) (by simp)
    simpa [P12147381319459983172.f1] using h
  have hf3 : P12147381319459983172.f1 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 5] (fun n f1 => f1 (n - 3) % 6) (n := 3) (by simp)
    simpa [P12147381319459983172.f1] using h
  have hf : ∀ k : ℕ, P12147381319459983172.f1 k = if k = 0 then 0 else if k % 3 = 0 then 5 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk0 : k = 0
      · subst hk0
        simpa using hf0
      by_cases hk3 : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hlt : k - 3 < k := by omega
        have hrec : P12147381319459983172.f1 k = P12147381319459983172.f1 (k - 3) % 6 := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 5] (fun n f1 => f1 (n - 3) % 6) (n := k) (by simp; omega)
          simpa [P12147381319459983172.f1, hlt] using h
        have hIH := IH (k - 3) hlt
        have hne : k - 3 ≠ 0 := by omega
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hrec, hIH, if_neg hne, hmod, if_neg hk0]
        split_ifs <;> norm_num
  have hf_1 : ∀ k : ℕ, P12147381319459983172.f1 (3 * k + 1) = 1 := by
    intro k
    rw [hf (3 * k + 1)]
    have hne : 3 * k + 1 ≠ 0 := by omega
    have hmod : (3 * k + 1) % 3 ≠ 0 := by omega
    simp [hne, hmod]
  have hf_2 : ∀ k : ℕ, P12147381319459983172.f1 (3 * k + 2) = 1 := by
    intro k
    rw [hf (3 * k + 2)]
    have hne : 3 * k + 2 ≠ 0 := by omega
    have hmod : (3 * k + 2) % 3 ≠ 0 := by omega
    simp [hne, hmod]
  have hf_3 : ∀ k : ℕ, P12147381319459983172.f1 (3 * k + 3) = 5 := by
    intro k
    rw [hf (3 * k + 3)]
    have hne : 3 * k + 3 ≠ 0 := by omega
    have hmod : (3 * k + 3) % 3 = 0 := by omega
    simp [hne, hmod]
  have hA : ∀ k : ℕ, (∑ j ∈ Finset.range (3 * k + 1), P12147381319459983172.f1 j) = 7 * k := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_one, hf0]
    | succ k ih =>
      have hB : (∑ j ∈ Finset.range (3 * k + 2), P12147381319459983172.f1 j) = 7 * k + 1 := by
        have e : 3 * k + 2 = (3 * k + 1) + 1 := by ring
        rw [e, Finset.sum_range_succ, ih, hf_1 k]
      have hC : (∑ j ∈ Finset.range (3 * k + 3), P12147381319459983172.f1 j) = 7 * k + 2 := by
        have e : 3 * k + 3 = (3 * k + 2) + 1 := by ring
        rw [e, Finset.sum_range_succ, hB, hf_2 k]
      have e2 : 3 * (k + 1) + 1 = (3 * k + 3) + 1 := by ring
      rw [e2, Finset.sum_range_succ, hC, hf_3 k]
      ring
  have hB_all : ∀ k : ℕ, (∑ j ∈ Finset.range (3 * k + 2), P12147381319459983172.f1 j) = 7 * k + 1 := by
    intro k
    have e : 3 * k + 2 = (3 * k + 1) + 1 := by ring
    rw [e, Finset.sum_range_succ, hA k, hf_1 k]
  have hC_all : ∀ k : ℕ, (∑ j ∈ Finset.range (3 * k + 3), P12147381319459983172.f1 j) = 7 * k + 2 := by
    intro k
    have e : 3 * k + 3 = (3 * k + 2) + 1 := by ring
    rw [e, Finset.sum_range_succ, hB_all k, hf_2 k]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
    have h : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [h, hs3]
    norm_num
  have hsqrt_neg : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
    have h : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
    rw [h, hs3]
    norm_num
  have hcosper : ∀ (k : ℕ) (x : ℝ), Real.cos ((k : ℝ) * (2 * Real.pi) + x) = Real.cos x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (((k + 1 : ℕ) : ℝ)) * (2 * Real.pi) + x = ((k : ℝ) * (2 * Real.pi) + x) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsinper : ∀ (k : ℕ) (x : ℝ), Real.sin ((k : ℝ) * (2 * Real.pi) + x) = Real.sin x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (((k + 1 : ℕ) : ℝ)) * (2 * Real.pi) + x = ((k : ℝ) * (2 * Real.pi) + x) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add_two_pi, ih]
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway (m : ℝ) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  intro n
  simp only [A047354.P12147381319459983172.a, A047354, A047354.P2490861339891534541.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have h := Nat.mod_lt n (by norm_num : 0 < 3)
    omega
  rcases hm with hm | hm | hm
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk
    have hcos : Real.cos (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hangle : 2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi / 3 := by
        push_cast
        ring
      rw [hangle, hcosper]
      have h2 : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h2, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have hangle : 2 * (((3 * k : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi / 3 := by
        push_cast
        ring
      rw [hangle, hsinper]
      have h2 : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h2, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hA k, ← hround (7 * k)]
    congr 1
    rw [hcos, hsin, hsqrt_pos]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    subst hk
    have hcos : Real.cos (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hangle : 2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + (Real.pi + Real.pi / 3) := by
        push_cast
        ring
      rw [hangle, hcosper]
      have h3 : Real.pi + Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [h3, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have hangle : 2 * (((3 * k + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + (Real.pi + Real.pi / 3) := by
        push_cast
        ring
      rw [hangle, hsinper]
      have h3 : Real.pi + Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [h3, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, hB_all k, ← hround (7 * k + 1)]
    congr 1
    rw [hcos, hsin, hsqrt_neg]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    subst hk
    have hcos : Real.cos (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 1 := by
      have hangle : 2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [hangle, hcosper, Real.cos_two_pi]
    have hsin : Real.sin (2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3) = 0 := by
      have hangle : 2 * (((3 * k + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [hangle, hsinper, Real.sin_two_pi]
    rw [show 3 * k + 2 + 1 = 3 * k + 3 by ring, hC_all k, ← hround (7 * k + 2)]
    congr 1
    rw [hcos, hsin]
    push_cast
    ring

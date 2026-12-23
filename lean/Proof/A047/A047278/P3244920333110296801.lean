import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=2` -/
theorem A047278.P3244920333110296801.correct : A047278.P3244920333110296801.Spec := by
  intro n
  have hf0 : P3244920333110296801.f1 0 = 1 := by
    have hlen : (0 : ℕ) < ([1, 1, 4, 2] : List ℕ).length := by
      show (0 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 0) hlen
    simpa [P3244920333110296801.f1] using h
  have hf1 : P3244920333110296801.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([1, 1, 4, 2] : List ℕ).length := by
      show (1 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 1) hlen
    simpa [P3244920333110296801.f1] using h
  have hf2 : P3244920333110296801.f1 2 = 4 := by
    have hlen : (2 : ℕ) < ([1, 1, 4, 2] : List ℕ).length := by
      show (2 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 2) hlen
    simpa [P3244920333110296801.f1] using h
  have hf3 : P3244920333110296801.f1 3 = 2 := by
    have hlen : (3 : ℕ) < ([1, 1, 4, 2] : List ℕ).length := by
      show (3 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 3) hlen
    simpa [P3244920333110296801.f1] using h
  have hf : ∀ k : ℕ, P3244920333110296801.f1 k =
      if k = 0 then 1 else if k % 3 = 1 then 1 else if k % 3 = 2 then 4 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hlt : k - 3 < k := by omega
        have hkrec : P3244920333110296801.f1 k = P3244920333110296801.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := k) (by show (4 : ℕ) ≤ k; omega)
          simpa [P3244920333110296801.f1, hlt] using h
        rw [hkrec, ih (k - 3) hlt]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        simp [hk0, hk30, hmod]
  have e1 : ∀ q : ℕ, P3244920333110296801.f1 (3 * q + 1) = 1 := by
    intro q
    rw [hf]
    have h1 : (3 * q + 1) % 3 = 1 := by omega
    have hne : 3 * q + 1 ≠ 0 := by omega
    simp [h1, hne]
  have e2 : ∀ q : ℕ, P3244920333110296801.f1 (3 * q + 2) = 4 := by
    intro q
    rw [hf]
    have h1 : (3 * q + 2) % 3 = 2 := by omega
    have hne : 3 * q + 2 ≠ 0 := by omega
    simp [h1, hne]
  have e3 : ∀ q : ℕ, P3244920333110296801.f1 (3 * q + 3) = 2 := by
    intro q
    rw [hf]
    have h1 : (3 * q + 3) % 3 = 0 := by omega
    have hne : 3 * q + 3 ≠ 0 := by omega
    simp [h1, hne]
  have e4 : ∀ q : ℕ, P3244920333110296801.f1 (3 * q + 4) = 1 := by
    intro q
    rw [hf]
    have h1 : (3 * q + 4) % 3 = 1 := by omega
    have hne : 3 * q + 4 ≠ 0 := by omega
    simp [h1, hne]
  have e5 : ∀ q : ℕ, P3244920333110296801.f1 (3 * q + 5) = 4 := by
    intro q
    rw [hf]
    have h1 : (3 * q + 5) % 3 = 2 := by omega
    have hne : 3 * q + 5 ≠ 0 := by omega
    simp [h1, hne]
  have hs0 : ∀ q : ℕ, ∑ j ∈ Finset.range (3 * q + 1), P3244920333110296801.f1 j = 7 * q + 1 := by
    intro q
    induction q with
    | zero => simp [hf0]
    | succ q ih =>
      have hsum : (∑ j ∈ Finset.range (3 * (q + 1) + 1), P3244920333110296801.f1 j) =
          (∑ j ∈ Finset.range (3 * q + 1), P3244920333110296801.f1 j) +
            P3244920333110296801.f1 (3 * q + 1) + P3244920333110296801.f1 (3 * q + 2) +
            P3244920333110296801.f1 (3 * q + 3) := by
        rw [show 3 * (q + 1) + 1 = 3 * q + 1 + 1 + 1 + 1 by ring]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hsum, ih, e1 q, e2 q, e3 q]
      ring
  have hs1 : ∀ q : ℕ, ∑ j ∈ Finset.range (3 * q + 2), P3244920333110296801.f1 j = 7 * q + 2 := by
    intro q
    induction q with
    | zero => simp [Finset.sum_range_succ, hf0, hf1]
    | succ q ih =>
      have hsum : (∑ j ∈ Finset.range (3 * (q + 1) + 2), P3244920333110296801.f1 j) =
          (∑ j ∈ Finset.range (3 * q + 2), P3244920333110296801.f1 j) +
            P3244920333110296801.f1 (3 * q + 2) + P3244920333110296801.f1 (3 * q + 3) +
            P3244920333110296801.f1 (3 * q + 4) := by
        rw [show 3 * (q + 1) + 2 = 3 * q + 2 + 1 + 1 + 1 by ring]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hsum, ih, e2 q, e3 q, e4 q]
      ring
  have hs2 : ∀ q : ℕ, ∑ j ∈ Finset.range (3 * q + 3), P3244920333110296801.f1 j = 7 * q + 6 := by
    intro q
    induction q with
    | zero => simp [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ q ih =>
      have hsum : (∑ j ∈ Finset.range (3 * (q + 1) + 3), P3244920333110296801.f1 j) =
          (∑ j ∈ Finset.range (3 * q + 3), P3244920333110296801.f1 j) +
            P3244920333110296801.f1 (3 * q + 3) + P3244920333110296801.f1 (3 * q + 4) +
            P3244920333110296801.f1 (3 * q + 5) := by
        rw [show 3 * (q + 1) + 3 = 3 * q + 3 + 1 + 1 + 1 by ring]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hsum, ih, e3 q, e4 q, e5 q]
      ring
  have cos_aux : ∀ (q : ℕ) (x : ℝ), Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro q
    induction q with
    | zero =>
      intro x
      simp
    | succ q ih =>
      intro x
      have hangle : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [hangle, Real.cos_add_two_pi, ih]
  have sin_aux : ∀ (q : ℕ) (x : ℝ), Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro q
    induction q with
    | zero =>
      intro x
      simp
    | succ q ih =>
      intro x
      have hangle : x + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [hangle, Real.sin_add_two_pi, ih]
  have hround : ∀ m : ℕ, SequenceMachineLib.roundAway ((m : ℝ)) = (m : ℤ) := by
    intro m
    unfold SequenceMachineLib.roundAway
    rw [if_pos (Nat.cast_nonneg m)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with hmod | hmod | hmod
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 3 * q := ⟨n / 3, by omega⟩
    have ha : P3244920333110296801.a (3 * q) = 7 * q + 1 := by
      simp only [P3244920333110296801.a, SequenceMachineLib.memo_apply]
      exact hs0 q
    have hangle : 2 * (3 * (q : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by ring
    have hbase : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have hcos : Real.cos (2 * (3 * (q : ℝ) + 1) * Real.pi / 3) = -(1 / 2) := by
      rw [hangle, cos_aux, hbase, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * (3 * (q : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [hangle, sin_aux, hbase, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hsqrt : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
      rw [show (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) by ring,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num
    have htrig : A047278.P9168122148482022948.a (3 * q) = ((7 * q + 1 : ℕ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcos, hsin, hsqrt]
      ring
    have hR : A047278 (3 * q + 1) = ((7 * q + 1 : ℕ) : ℤ) := by
      simp only [A047278]
      rw [show 3 * q + 1 - 1 = 3 * q by omega, htrig]
      exact hround _
    rw [ha, hR]
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    have ha : P3244920333110296801.a (3 * q + 1) = 7 * q + 2 := by
      simp only [P3244920333110296801.a, SequenceMachineLib.memo_apply]
      exact hs1 q
    have hangle : 2 * (3 * (q : ℝ) + 1 + 1) * Real.pi / 3 =
        4 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by ring
    have hbase : 4 * Real.pi / 3 = Real.pi + Real.pi / 3 := by ring
    have hcos : Real.cos (2 * (3 * (q : ℝ) + 1 + 1) * Real.pi / 3) = -(1 / 2) := by
      rw [hangle, cos_aux, hbase, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hsin : Real.sin (2 * (3 * (q : ℝ) + 1 + 1) * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [hangle, sin_aux, hbase, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hsqrt : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
      rw [show (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -(2 * (Real.sqrt 3 * Real.sqrt 3)) by ring,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num
    have htrig : A047278.P9168122148482022948.a (3 * q + 1) = ((7 * q + 2 : ℕ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcos, hsin, hsqrt]
      ring
    have hR : A047278 (3 * q + 1 + 1) = ((7 * q + 2 : ℕ) : ℤ) := by
      simp only [A047278]
      rw [show 3 * q + 1 + 1 - 1 = 3 * q + 1 by omega, htrig]
      exact hround _
    rw [ha, hR]
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    have ha : P3244920333110296801.a (3 * q + 2) = 7 * q + 6 := by
      simp only [P3244920333110296801.a, SequenceMachineLib.memo_apply]
      exact hs2 q
    have hangle : 2 * (3 * (q : ℝ) + 2 + 1) * Real.pi / 3 =
        0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    have hcos : Real.cos (2 * (3 * (q : ℝ) + 2 + 1) * Real.pi / 3) = 1 := by
      rw [hangle, cos_aux]
      simp
    have hsin : Real.sin (2 * (3 * (q : ℝ) + 2 + 1) * Real.pi / 3) = 0 := by
      rw [hangle, sin_aux]
      simp
    have htrig : A047278.P9168122148482022948.a (3 * q + 2) = ((7 * q + 6 : ℕ) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hcos, hsin]
      ring
    have hR : A047278 (3 * q + 2 + 1) = ((7 * q + 6 : ℕ) : ℤ) := by
      simp only [A047278]
      rw [show 3 * q + 2 + 1 - 1 = 3 * q + 2 by omega, htrig]
      exact hround _
    rw [ha, hR]

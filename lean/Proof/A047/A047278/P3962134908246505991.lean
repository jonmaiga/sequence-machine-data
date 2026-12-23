import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=2` -/
theorem A047278.P3962134908246505991.correct : A047278.P3962134908246505991.Spec := by
  intro n
  have hf0 : P3962134908246505991.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P3962134908246505991.f1] using h
  have hf1val : P3962134908246505991.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P3962134908246505991.f1] using h
  have hf2val : P3962134908246505991.f1 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P3962134908246505991.f1] using h
  have hf3val : P3962134908246505991.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P3962134908246505991.f1] using h
  have hfstep : ∀ n, 4 ≤ n → P3962134908246505991.f1 n = P3962134908246505991.f1 (n - 3) := by
    intro n hn
    have hlen : ([1, 1, 4, 2] : List ℕ).length ≤ n := by
      show 4 ≤ n
      exact hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 4, 2] (fun n f1 => f1 (n - 3)) (n := n) hlen
    simpa [P3962134908246505991.f1, show n - 3 < n by omega] using h
  have hfper1 : ∀ m, P3962134908246505991.f1 (3 * m + 1) = 1 := by
    intro m
    induction m with
    | zero => simpa using hf1val
    | succ k ih =>
      have h := hfstep (3 * k + 4) (by omega)
      have h' : P3962134908246505991.f1 (3 * k + 4) = P3962134908246505991.f1 (3 * k + 1) := by
        simpa [show 3 * k + 4 - 3 = 3 * k + 1 by omega] using h
      have e : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
      rw [e, h', ih]
  have hfper2 : ∀ m, P3962134908246505991.f1 (3 * m + 2) = 4 := by
    intro m
    induction m with
    | zero => simpa using hf2val
    | succ k ih =>
      have h := hfstep (3 * k + 5) (by omega)
      have h' : P3962134908246505991.f1 (3 * k + 5) = P3962134908246505991.f1 (3 * k + 2) := by
        simpa [show 3 * k + 5 - 3 = 3 * k + 2 by omega] using h
      have e : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
      rw [e, h', ih]
  have hfper3 : ∀ m, P3962134908246505991.f1 (3 * m + 3) = 2 := by
    intro m
    induction m with
    | zero => simpa using hf3val
    | succ k ih =>
      have h := hfstep (3 * k + 6) (by omega)
      have h' : P3962134908246505991.f1 (3 * k + 6) = P3962134908246505991.f1 (3 * k + 3) := by
        simpa [show 3 * k + 6 - 3 = 3 * k + 3 by omega] using h
      have e : 3 * (k + 1) + 3 = 3 * k + 6 := by ring
      rw [e, h', ih]
  have ha_def : ∀ n, P3962134908246505991.a n = ∑ j ∈ Finset.range (n + 1), P3962134908246505991.f1 j := by
    intro n
    rfl
  have ha_step : ∀ n, P3962134908246505991.a (n + 1) = P3962134908246505991.a n + P3962134908246505991.f1 (n + 1) := by
    intro n
    rw [ha_def (n + 1), ha_def n, Finset.sum_range_succ]
  have ha_form : ∀ m, P3962134908246505991.a (3 * m) = 7 * m + 1 ∧ P3962134908246505991.a (3 * m + 1) = 7 * m + 2 ∧ P3962134908246505991.a (3 * m + 2) = 7 * m + 6 := by
    intro m
    induction m with
    | zero =>
      have ha0 : P3962134908246505991.a 0 = 1 := by
        simp [ha_def 0, hf0]
      have ha1 : P3962134908246505991.a 1 = 2 := by
        have h := ha_step 0
        simpa [ha0, hf1val] using h
      have ha2 : P3962134908246505991.a 2 = 6 := by
        have h := ha_step 1
        simpa [ha1, hf2val] using h
      exact ⟨by simpa using ha0, by simpa using ha1, by simpa using ha2⟩
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hA0 : P3962134908246505991.a (3 * (k + 1)) = 7 * (k + 1) + 1 := by
        rw [show 3 * (k + 1) = (3 * k + 2) + 1 by ring, ha_step (3 * k + 2), ih2, show (3 * k + 2) + 1 = 3 * k + 3 by ring, hfper3 k] <;> omega
      have hA1 : P3962134908246505991.a (3 * (k + 1) + 1) = 7 * (k + 1) + 2 := by
        rw [show 3 * (k + 1) + 1 = (3 * (k + 1)) + 1 by ring, ha_step (3 * (k + 1)), hA0, hfper1 (k + 1)] <;> omega
      have hA2 : P3962134908246505991.a (3 * (k + 1) + 2) = 7 * (k + 1) + 6 := by
        rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by ring, ha_step (3 * (k + 1) + 1), hA1, show (3 * (k + 1) + 1) + 1 = 3 * (k + 1) + 2 by ring, hfper2 (k + 1)] <;> omega
      exact ⟨hA0, hA1, hA2⟩
  have hcos_per : ∀ (m : ℕ) (x : ℝ), Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro m
    induction m with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      have e : x + (((k + 1 : ℕ) : ℝ)) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.cos_add_two_pi, ih x]
  have hsin_per : ∀ (m : ℕ) (x : ℝ), Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro m
    induction m with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      have e : x + (((k + 1 : ℕ) : ℝ)) * (2 * Real.pi) = (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add_two_pi, ih x]
  have hround : ∀ q : ℕ, SequenceMachineLib.roundAway (q : ℝ) = (q : ℤ) := by
    intro q
    have hfloor : ⌊(q : ℝ) + 1 / 2⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), hfloor]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
    omega
  rcases hmod with h | h | h
  · have hex : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    obtain ⟨m, rfl⟩ := hex
    have hb : A047278.P9168122148482022948.a (3 * m) = ((7 * m + 1 : ℕ) : ℝ) := by
      have hangle : 2 * (((3 * m : ℕ) : ℝ) + 1) * Real.pi / 3 = (Real.pi - Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hangle, hcos_per, hsin_per, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      linear_combination (2 / 9 : ℝ) * hsqrt
    have hR : A047278 (3 * m + 1) = ((7 * m + 1 : ℕ) : ℤ) := by
      have hsub : 3 * m + 1 - 1 = 3 * m := by omega
      show SequenceMachineLib.roundAway (A047278.P9168122148482022948.a (3 * m + 1 - 1)) = ((7 * m + 1 : ℕ) : ℤ)
      rw [hsub, hb]
      exact hround _
    rw [hR, (ha_form m).1]
  · have hex : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    obtain ⟨m, rfl⟩ := hex
    have hb : A047278.P9168122148482022948.a (3 * m + 1) = ((7 * m + 2 : ℕ) : ℝ) := by
      have hangle : 2 * (((3 * m + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 = (Real.pi / 3 + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hangle, hcos_per, hsin_per, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      linear_combination (-2 / 9 : ℝ) * hsqrt
    have hR : A047278 (3 * m + 1 + 1) = ((7 * m + 2 : ℕ) : ℤ) := by
      have hsub : 3 * m + 1 + 1 - 1 = 3 * m + 1 := by omega
      show SequenceMachineLib.roundAway (A047278.P9168122148482022948.a (3 * m + 1 + 1 - 1)) = ((7 * m + 2 : ℕ) : ℤ)
      rw [hsub, hb]
      exact hround _
    rw [hR, (ha_form m).2.1]
  · have hex : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    obtain ⟨m, rfl⟩ := hex
    have hb : A047278.P9168122148482022948.a (3 * m + 2) = ((7 * m + 6 : ℕ) : ℝ) := by
      have hangle : 2 * (((3 * m + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 = 0 + (((m + 1 : ℕ) : ℝ)) * (2 * Real.pi) := by
        push_cast
        ring
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      rw [hangle, hcos_per, hsin_per]
      simp only [Real.cos_zero, Real.sin_zero]
      push_cast
      ring
    have hR : A047278 (3 * m + 2 + 1) = ((7 * m + 6 : ℕ) : ℤ) := by
      have hsub : 3 * m + 2 + 1 - 1 = 3 * m + 2 := by omega
      show SequenceMachineLib.roundAway (A047278.P9168122148482022948.a (3 * m + 2 + 1 - 1)) = ((7 * m + 6 : ℕ) : ℤ)
      rw [hsub, hb]
      exact hround _
    rw [hR, (ha_form m).2.2]

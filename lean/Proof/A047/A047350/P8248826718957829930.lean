import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(21*(n+1)-21-6*cos(2*(n+1)*π/3)+4*sqrt(3)*sin(2*(n+1)*π/3))/9` -/
theorem A047350.P8248826718957829930.correct : A047350.P8248826718957829930.Spec := by
  intro n
  have ha_def : ∀ m : ℕ, P10128043703620444739.a m =
      SequenceMachineLib.rec [1, 2, 4] (fun n a => a (n - 3) + 7) m := by
    intro m
    rfl
  have hbase0 : P10128043703620444739.a 0 = 1 := by
    rw [ha_def 0]
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 4] : List ℕ)) (step := fun (n : ℕ) (a : ℕ → ℕ) => a (n - 3) + 7) (n := 0) (by decide)
    simpa using h
  have hbase1 : P10128043703620444739.a 1 = 2 := by
    rw [ha_def 1]
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 4] : List ℕ)) (step := fun (n : ℕ) (a : ℕ → ℕ) => a (n - 3) + 7) (n := 1) (by decide)
    simpa using h
  have hbase2 : P10128043703620444739.a 2 = 4 := by
    rw [ha_def 2]
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 4] : List ℕ)) (step := fun (n : ℕ) (a : ℕ → ℕ) => a (n - 3) + 7) (n := 2) (by decide)
    simpa using h
  have hstep : ∀ n : ℕ, 3 ≤ n → P10128043703620444739.a n = P10128043703620444739.a (n - 3) + 7 := by
    intro n hn
    rw [ha_def n, ha_def (n - 3)]
    have h := SequenceMachineLib.rec_of_le (seeds := ([1, 2, 4] : List ℕ)) (step := fun (n : ℕ) (a : ℕ → ℕ) => a (n - 3) + 7) (n := n) hn
    have hlt : n - 3 < n := by omega
    simpa [hlt] using h
  have hb0 : ∀ k : ℕ, P10128043703620444739.a (3 * k) = 1 + 7 * k := by
    intro k
    induction k with
    | zero => simpa using hbase0
    | succ k ih =>
      have e : 3 * (k + 1) = 3 * k + 3 := by ring
      rw [e, hstep (3 * k + 3) (by omega)]
      have e2 : 3 * k + 3 - 3 = 3 * k := by omega
      rw [e2, ih]
      ring
  have hb1 : ∀ k : ℕ, P10128043703620444739.a (3 * k + 1) = 2 + 7 * k := by
    intro k
    induction k with
    | zero => simpa using hbase1
    | succ k ih =>
      have e : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by ring
      rw [e, hstep (3 * k + 1 + 3) (by omega)]
      have e2 : 3 * k + 1 + 3 - 3 = 3 * k + 1 := by omega
      rw [e2, ih]
      ring
  have hb2 : ∀ k : ℕ, P10128043703620444739.a (3 * k + 2) = 4 + 7 * k := by
    intro k
    induction k with
    | zero => simpa using hbase2
    | succ k ih =>
      have e : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by ring
      rw [e, hstep (3 * k + 2 + 3) (by omega)]
      have e2 : 3 * k + 2 + 3 - 3 = 3 * k + 2 := by omega
      rw [e2, ih]
      ring
  have hdef : ∀ m : ℕ, P8248826718957829930.a m =
      (((21 * (m + 1) : ℤ) - 21 : ℝ) - 6 * Real.cos ((2 * (m + 1) : ℝ) * Real.pi / 3) + 4 * Real.sqrt (3 : ℝ) * Real.sin ((2 * (m + 1) : ℝ) * Real.pi / 3)) / 9 := by
    intro m
    rfl
  have hR : ∀ m : ℕ, (A047350 (m + 1) : ℝ) = (P10128043703620444739.a m : ℝ) := by
    intro m
    simp [A047350]
  have hcos_per : ∀ (t : ℕ) (x : ℝ),
      Real.cos (x + (t : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (t : ℕ) (x : ℝ),
      Real.sin (x + (t : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      have e : x + ((t : ℝ) + 1) * (2 * Real.pi) =
          (x + (t : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = (-(1 / 2) : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    ring
  have ht0 : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 6 := by
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have e : 4 * Real.sqrt (3 : ℝ) * (Real.sqrt (3 : ℝ) / 2) = 2 * (Real.sqrt (3 : ℝ)) ^ 2 := by ring
    rw [e, hs]
    norm_num
  have ht1 : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -6 := by
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have e : 4 * Real.sqrt (3 : ℝ) * (-(Real.sqrt (3 : ℝ) / 2)) = -2 * (Real.sqrt (3 : ℝ)) ^ 2 := by ring
    rw [e, hs]
    norm_num
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
    refine ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), ?_⟩
    have h := Nat.mod_add_div n 3
    omega
  have hcosθ : Real.cos (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.cos (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hcos_per k]
  have hsinθ : Real.sin (2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3) =
      Real.sin (2 * ((r : ℝ) + 1) * Real.pi / 3) := by
    have e : 2 * (((3 * k + r : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (2 * ((r : ℝ) + 1) * Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [e, hsin_per k]
  rw [hdef (3 * k + r), hR (3 * k + r), hcosθ, hsinθ]
  interval_cases r
  · have hb_eq : P10128043703620444739.a (3 * k + 0) = 1 + 7 * k := by simpa using hb0 k
    rw [hb_eq]
    simp only [Nat.cast_zero]
    have eang : 2 * ((0 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi / 3 := by ring
    rw [eang, hcos23, hsin23, ht0]
    push_cast
    ring
  · have hb_eq : P10128043703620444739.a (3 * k + 1) = 2 + 7 * k := hb1 k
    rw [hb_eq]
    simp only [Nat.cast_one]
    have eang : 2 * ((1 : ℝ) + 1) * Real.pi / 3 = 4 * Real.pi / 3 := by ring
    rw [eang, hcos43, hsin43, ht1]
    push_cast
    ring
  · have hb_eq : P10128043703620444739.a (3 * k + 2) = 4 + 7 * k := hb2 k
    rw [hb_eq]
    simp only [Nat.cast_ofNat]
    have eang : 2 * ((2 : ℝ) + 1) * Real.pi / 3 = 2 * Real.pi := by ring
    rw [eang, Real.cos_two_pi, Real.sin_two_pi]
    push_cast
    ring

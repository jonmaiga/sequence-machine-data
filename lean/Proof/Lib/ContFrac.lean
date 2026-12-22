import SequenceMachineLib
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-! # Continued fractions of square roots

The continued fraction `GenContFract.of √D` of a non-square `D`, read off one period of its complete quotients
`(√D + P) / Q`, and its convergents.

- `valid D m Ps Qs` checks, by computation (`decide +kernel`), that `m = ⌊√D⌋` and that `Ps`, `Qs` are `P` and `Q` of
  the complete quotients `1, ..., L` of `√D`, one period: each step `(√D + P) / Q ↦ 1 / fract((√D + P) / Q)` is
  `(√D + P') / Q'` with `P' = a Q - P`, `a = (m + P) / Q` and `D - P'² = Q Q'`, and the last one leads back to the
  first. From it: the partial denominators of `√D` are `pd m Ps Qs` (`partDens_of_sqrt`), the head is `m`, and the
  numerators and denominators of the convergents are the solutions `sol` of `u (k + 2) = pd k * u (k + 1) + u k`
  with first values `1, m` and `0, 1` (`nums_of_sqrt`, `dens_of_sqrt`).
- Coefficients of period `L` make every solution satisfy `u (j + 2L) = tr * u (j + L) - det * u j` (`period_rec`),
  with the trace and determinant of the step over a period. So a program of that recurrence equals the convergents
  once it does below where its recurrence starts (`eq_sol_of_rec`); the same for a periodic program and the terms
  (`eq_terms`).
- `ogfVals` computes the values of an `ogf` program by structural recursion, so that the kernel can compare its first
  values (`ogf_eq_vals`).
-/

namespace SequenceProof.SqrtCF

/-! ## Two-term recurrences -/

/-- `(u k, u (k + 1))` of the solution of `u (k + 2) = b k * u (k + 1) + u k` with `u 0 = u0` and `u 1 = u1`. -/
def solPair (b : ℕ → ℤ) (u0 u1 : ℤ) : ℕ → ℤ × ℤ
  | 0 => (u0, u1)
  | k + 1 => ((solPair b u0 u1 k).2, b k * (solPair b u0 u1 k).2 + (solPair b u0 u1 k).1)

/-- The solution of `u (k + 2) = b k * u (k + 1) + u k` with `u 0 = u0` and `u 1 = u1`. -/
def sol (b : ℕ → ℤ) (u0 u1 : ℤ) (k : ℕ) : ℤ :=
  (solPair b u0 u1 k).1

section Recurrence

variable {b : ℕ → ℤ} {u0 u1 : ℤ}

theorem sol_zero : sol b u0 u1 0 = u0 := rfl

theorem sol_one : sol b u0 u1 1 = u1 := rfl

theorem sol_succ_succ (k : ℕ) : sol b u0 u1 (k + 2) = b k * sol b u0 u1 (k + 1) + sol b u0 u1 k := rfl

/-- `u` solves the recurrence with coefficients `b`. -/
def IsSol (b : ℕ → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ k, u (k + 2) = b k * u (k + 1) + u k

theorem isSol_sol : IsSol b (sol b u0 u1) :=
  sol_succ_succ

/-- A solution is a combination of the solutions with first values `1, 0` and `0, 1`. -/
theorem eq_comb {u : ℕ → ℤ} (hu : IsSol b u) (k : ℕ) : u k = u 0 * sol b 1 0 k + u 1 * sol b 0 1 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [sol_zero]
    | 1 => simp [sol_one]
    | k + 2 =>
      rw [hu k, ih k (by omega), ih (k + 1) (by omega), sol_succ_succ (b := b) (u0 := 1), sol_succ_succ (b := b) (u0 := 0)]
      ring

theorem isSol_shift {L : ℕ} (hb : ∀ k, b (k + L) = b k) {u : ℕ → ℤ} (hu : IsSol b u) :
    IsSol b fun k => u (k + L) := by
  intro k
  simp only
  rw [show k + 2 + L = k + L + 2 by omega, hu, hb, show k + L + 1 = k + 1 + L by omega]

/-- The trace of the step of the recurrence over `L` terms. -/
def tr (b : ℕ → ℤ) (L : ℕ) : ℤ :=
  sol b 1 0 L + sol b 0 1 (L + 1)

/-- The determinant of the step of the recurrence over `L` terms. -/
def det (b : ℕ → ℤ) (L : ℕ) : ℤ :=
  sol b 1 0 L * sol b 0 1 (L + 1) - sol b 0 1 L * sol b 1 0 (L + 1)

/-- With coefficients of period `L`, a solution satisfies the recurrence of the characteristic polynomial of the step
over a period (Cayley–Hamilton): the shift by `L` maps the solutions, a plane, to themselves. -/
theorem period_rec {L : ℕ} (hb : ∀ k, b (k + L) = b k) {u : ℕ → ℤ} (hu : IsSol b u) (j : ℕ) :
    u (j + 2 * L) = tr b L * u (j + L) - det b L * u j := by
  have hb2 : ∀ k, b (k + 2 * L) = b k := fun k => by rw [two_mul, ← add_assoc, hb, hb]
  have h0 := eq_comb hu
  have hw := eq_comb (isSol_shift hb hu)
  have hz := eq_comb (isSol_shift hb2 hu)
  have e1 : u (0 + 2 * L) = u (0 + L) * sol b 1 0 L + u (1 + L) * sol b 0 1 L := by
    rw [show 0 + 2 * L = L + L by omega]; exact hw L
  have e2 : u (1 + 2 * L) = u (0 + L) * sol b 1 0 (L + 1) + u (1 + L) * sol b 0 1 (L + 1) := by
    rw [show 1 + 2 * L = L + 1 + L by omega]; exact hw (L + 1)
  have e3 : u (0 + L) = u 0 * sol b 1 0 L + u 1 * sol b 0 1 L := by rw [zero_add]; exact h0 L
  have e4 : u (1 + L) = u 0 * sol b 1 0 (L + 1) + u 1 * sol b 0 1 (L + 1) := by rw [add_comm]; exact h0 (L + 1)
  rw [hz j, hw j, h0 j, e1, e2, e3, e4, tr, det]
  ring

end Recurrence

/-! ## The complete quotients of `√D` -/

/-- The partial denominator `k` of `√D`, its term `k + 1`: `(m + P) / Q = ⌊(√D + P) / Q⌋` of its complete quotient
`k + 1`. `Ps` and `Qs` hold `P` and `Q` of the complete quotients `1, ..., L`. -/
def pd (m : ℤ) (Ps Qs : List ℤ) (k : ℕ) : ℤ :=
  (m + Ps.getD (k % Ps.length) 0) / Qs.getD (k % Ps.length) 0

theorem pd_period (m : ℤ) (Ps Qs : List ℤ) (k : ℕ) : pd m Ps Qs (k + Ps.length) = pd m Ps Qs k := by
  simp only [pd, Nat.add_mod_right]

/-- The step from the complete quotient `(√D + P) / Q` to `(√D + P') / Q'`. -/
def stepOk (D m P Q P' Q' : ℤ) : Bool :=
  P' == (m + P) / Q * Q - P && D - P' * P' == Q * Q'

/-- `m = ⌊√D⌋`, and `Ps`, `Qs` are `P` and `Q` of a period of the complete quotients `(√D + P) / Q` of `√D`, from the
first one on. -/
def valid (D : ℕ) (m : ℤ) (Ps Qs : List ℤ) : Bool :=
  decide (0 ≤ m) && decide (m * m ≤ D) && decide ((D : ℤ) < (m + 1) * (m + 1)) && decide (0 < Ps.length) &&
    Qs.length == Ps.length && Qs.all (fun q => decide (0 < q)) &&
    stepOk D m 0 1 (Ps.getD 0 0) (Qs.getD 0 0) &&
    (List.range Ps.length).all fun j =>
      stepOk D m (Ps.getD j 0) (Qs.getD j 0) (Ps.getD ((j + 1) % Ps.length) 0) (Qs.getD ((j + 1) % Ps.length) 0)

theorem sqrt_bounds {D : ℕ} {m : ℤ} (h0 : 0 ≤ m) (h1 : m * m ≤ D) (h2 : (D : ℤ) < (m + 1) * (m + 1)) :
    (m : ℝ) ≤ √(D : ℝ) ∧ √(D : ℝ) < m + 1 := by
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast h0
  have h1' : (m : ℝ) * m ≤ D := by exact_mod_cast h1
  have h2' : (D : ℝ) < (m + 1) * (m + 1) := by exact_mod_cast h2
  constructor
  · calc (m : ℝ) = √((m : ℝ) * m) := (Real.sqrt_mul_self hm).symm
      _ ≤ √(D : ℝ) := Real.sqrt_le_sqrt h1'
  · calc √(D : ℝ) < √(((m : ℝ) + 1) * (m + 1)) := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h2'
      _ = m + 1 := Real.sqrt_mul_self (by linarith)

/-- One step of the algorithm for `√D`. -/
theorem step {D : ℕ} {m P Q P' Q' : ℤ} (hm : (m : ℝ) ≤ √(D : ℝ) ∧ √(D : ℝ) < m + 1) (hQ : 0 < Q) (hQ' : 0 < Q')
    (hP : P' = (m + P) / Q * Q - P) (hD : (D : ℤ) - P' * P' = Q * Q') :
    ⌊(√(D : ℝ) + P) / Q⌋ = (m + P) / Q ∧ Int.fract ((√(D : ℝ) + P) / Q) ≠ 0 ∧
      (Int.fract ((√(D : ℝ) + P) / Q))⁻¹ = (√(D : ℝ) + P') / Q' := by
  have hss : √(D : ℝ) * √(D : ℝ) = D := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 ≤ √(D : ℝ) := Real.sqrt_nonneg _
  have ha1 : (m + P) / Q * Q ≤ m + P := Int.ediv_mul_le _ (ne_of_gt hQ)
  have ha2 : m + P + 1 ≤ ((m + P) / Q + 1) * Q := by
    have := Int.lt_ediv_add_one_mul_self (m + P) hQ
    linarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQr' : (0 : ℝ) < Q' := by exact_mod_cast hQ'
  have hfl : ⌊(√(D : ℝ) + P) / Q⌋ = (m + P) / Q := by
    rw [Int.floor_eq_iff, le_div_iff₀ hQr, div_lt_iff₀ hQr]
    have h1 : (((m + P) / Q * Q : ℤ) : ℝ) ≤ ((m + P : ℤ) : ℝ) := by exact_mod_cast ha1
    have h2 : ((m + P + 1 : ℤ) : ℝ) ≤ ((((m + P) / Q + 1) * Q : ℤ) : ℝ) := by exact_mod_cast ha2
    push_cast at h1 h2
    constructor <;> nlinarith [hm.1, hm.2]
  have hfr : Int.fract ((√(D : ℝ) + P) / Q) = (√(D : ℝ) - P') / Q := by
    rw [Int.fract, hfl, hP]
    push_cast
    field_simp
    ring
  have hlt : (P' : ℝ) < √(D : ℝ) := by
    have hpp : ((P' * P' : ℤ) : ℝ) < D := by
      have : (0 : ℤ) < Q * Q' := mul_pos hQ hQ'
      exact_mod_cast (by linarith : P' * P' < (D : ℤ))
    push_cast at hpp
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hfl, ?_, ?_⟩
  · rw [hfr]
    exact div_ne_zero (by linarith) (ne_of_gt hQr)
  · rw [hfr, inv_div, div_eq_div_iff (by linarith) (ne_of_gt hQr')]
    have hD' : ((D : ℤ) : ℝ) - P' * P' = Q * Q' := by exact_mod_cast hD
    push_cast at hD'
    linear_combination -hD' - hss

/-- The continued fraction of `x 0` when `x` are its complete quotients. -/
theorem of_get?_of_quot (x : ℕ → ℝ) (hx : ∀ k, x (k + 1) = (Int.fract (x k))⁻¹)
    (hfr : ∀ k, Int.fract (x k) ≠ 0) (n : ℕ) :
    ∀ k, (GenContFract.of (x k)).s.get? n = some ⟨1, (⌊x (k + n + 1)⌋ : ℝ)⟩ := by
  induction n with
  | zero =>
    intro k
    have h := GenContFract.of_s_head (hfr k)
    rw [← hx k] at h
    exact h
  | succ n ih =>
    intro k
    rw [GenContFract.of_s_succ, ← hx k, ih (k + 1), show k + 1 + n + 1 = k + (n + 1) + 1 by omega]

section Sqrt

variable {D : ℕ} {m : ℤ} {Ps Qs : List ℤ}

/-- The complete quotients of `√D`: `quot 0 = √D`, then `(√D + P) / Q` with `P` and `Q` from `Ps` and `Qs`. -/
noncomputable def quot (D : ℕ) (Ps Qs : List ℤ) : ℕ → ℝ
  | 0 => √(D : ℝ)
  | k + 1 => (√(D : ℝ) + Ps.getD (k % Ps.length) 0) / Qs.getD (k % Ps.length) 0

private theorem stepOk_facts {D m P Q P' Q' : ℤ} (h : stepOk D m P Q P' Q' = true) :
    P' = (m + P) / Q * Q - P ∧ D - P' * P' = Q * Q' := by
  simpa only [stepOk, Bool.and_eq_true, beq_iff_eq] using h

private theorem valid_facts (hv : valid D m Ps Qs = true) :
    ((m : ℝ) ≤ √(D : ℝ) ∧ √(D : ℝ) < m + 1) ∧ 0 < Ps.length ∧ (∀ j < Ps.length, 0 < Qs.getD j 0) ∧
      stepOk D m 0 1 (Ps.getD 0 0) (Qs.getD 0 0) = true ∧
      ∀ j < Ps.length, stepOk D m (Ps.getD j 0) (Qs.getD j 0) (Ps.getD ((j + 1) % Ps.length) 0)
        (Qs.getD ((j + 1) % Ps.length) 0) = true := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hL⟩, hlen⟩, hQ⟩, hs0⟩, hs⟩ := hv
  refine ⟨sqrt_bounds h0 h1 h2, hL, fun j hj => ?_, hs0, hs⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hQ _ (List.getElem_mem _)

private theorem quot_step (hv : valid D m Ps Qs = true) (k : ℕ) :
    ⌊quot D Ps Qs k⌋ = (if k = 0 then m else pd m Ps Qs (k - 1)) ∧ Int.fract (quot D Ps Qs k) ≠ 0 ∧
      (Int.fract (quot D Ps Qs k))⁻¹ = quot D Ps Qs (k + 1) := by
  obtain ⟨hb, hL, hQ, hs0, hs⟩ := valid_facts hv
  cases k with
  | zero =>
    obtain ⟨hP', hD'⟩ := stepOk_facts hs0
    have h := step (P := 0) (Q := 1) hb one_pos (hQ 0 hL) hP' hD'
    simp only [Int.cast_zero, add_zero, Int.cast_one, div_one, Int.ediv_one] at h
    simp only [quot, Nat.zero_mod, ↓reduceIte]
    exact h
  | succ k =>
    have hj : k % Ps.length < Ps.length := Nat.mod_lt _ hL
    obtain ⟨hP', hD'⟩ := stepOk_facts (hs _ hj)
    have h := step hb (hQ _ hj) (hQ _ (Nat.mod_lt _ hL)) hP' hD'
    simp only [quot, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pd]
    rw [show (k + 1) % Ps.length = (k % Ps.length + 1) % Ps.length by rw [Nat.mod_add_mod]]
    exact h

/-- The head of the continued fraction of `√D` is `m`. -/
theorem h_of_sqrt (hv : valid D m Ps Qs = true) : (GenContFract.of (√(D : ℝ))).h = m := by
  have h := (quot_step hv 0).1
  simp only [quot, ↓reduceIte] at h
  rw [GenContFract.of_h_eq_floor, h]

/-- The pairs of the continued fraction of `√D`: `⟨1, pd m Ps Qs n⟩`. -/
theorem get?_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (GenContFract.of (√(D : ℝ))).s.get? n = some ⟨1, (pd m Ps Qs n : ℝ)⟩ := by
  have h := of_get?_of_quot (quot D Ps Qs) (fun k => (quot_step hv k).2.2.symm) (fun k => (quot_step hv k).2.1) n 0
  have hf := (quot_step hv (n + 1)).1
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hf
  rw [zero_add, hf] at h
  exact h

/-- The partial denominators of `√D`. -/
theorem partDens_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (GenContFract.of (√(D : ℝ))).partDens.get? n = some (pd m Ps Qs n : ℝ) := by
  rw [GenContFract.partDens, Stream'.Seq.map_get?, get?_of_sqrt hv]
  rfl

/-- The continuants of `√D`. -/
theorem contsAux_of_sqrt (hv : valid D m Ps Qs = true) (k : ℕ) :
    (GenContFract.of (√(D : ℝ))).contsAux k =
      ⟨(sol (pd m Ps Qs) 1 m k : ℝ), (sol (pd m Ps Qs) 0 1 k : ℝ)⟩ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [GenContFract.zeroth_contAux_eq_one_zero, sol_zero]
    | 1 => rw [GenContFract.first_contAux_eq_h_one, h_of_sqrt hv]; simp [sol_one]
    | k + 2 =>
      rw [GenContFract.contsAux_recurrence (get?_of_sqrt hv k) (ih k (by omega)) (ih (k + 1) (by omega)),
        sol_succ_succ, sol_succ_succ]
      push_cast
      ring_nf

/-- The numerators of the convergents of `√D`. -/
theorem nums_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (GenContFract.of (√(D : ℝ))).nums n = (sol (pd m Ps Qs) 1 m (n + 1) : ℝ) := by
  rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, contsAux_of_sqrt hv]

/-- The denominators of the convergents of `√D`. -/
theorem dens_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (GenContFract.of (√(D : ℝ))).dens n = (sol (pd m Ps Qs) 0 1 (n + 1) : ℝ) := by
  rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, contsAux_of_sqrt hv]

/-- The numerators of the convergents of `√D` after `1`, the numerator before the first one. -/
theorem nums'_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (if n = 0 then 1 else (GenContFract.of (√(D : ℝ))).nums (n - 1)) = (sol (pd m Ps Qs) 1 m n : ℝ) := by
  cases n with
  | zero => simp [sol_zero]
  | succ n => simp [nums_of_sqrt hv]

/-- The denominators of the convergents of `√D` after `0`, the denominator before the first one. -/
theorem dens'_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (if n = 0 then 0 else (GenContFract.of (√(D : ℝ))).dens (n - 1)) = (sol (pd m Ps Qs) 0 1 n : ℝ) := by
  cases n with
  | zero => simp [sol_zero]
  | succ n => simp [dens_of_sqrt hv]

/-- The terms of the continued fraction of `√D`: the head, then the partial denominators. -/
theorem terms_of_sqrt (hv : valid D m Ps Qs = true) (n : ℕ) :
    (if n = 0 then (GenContFract.of (√(D : ℝ))).h else ((GenContFract.of (√(D : ℝ))).partDens.get? (n - 1)).getD 0) =
      ((if n = 0 then m else pd m Ps Qs (n - 1) : ℤ) : ℝ) := by
  cases n with
  | zero => rw [ite_eq_left rfl, ite_eq_left rfl, h_of_sqrt hv]
  | succ n => simp [partDens_of_sqrt hv]

end Sqrt

/-! ## Programs that are the convergents or the terms -/

/-- A sequence that satisfies the recurrence of a period from `K` on equals a solution, shifted by `s`, everywhere when
it does below `K`. -/
theorem eq_sol_of_rec {m : ℤ} {Ps Qs : List ℤ} {f : ℕ → ℤ} {u0 u1 : ℤ} {s K L L2 : ℕ} {t d : ℤ}
    (hL : Ps.length = L) (hL2 : L2 = 2 * L) (hK : L2 ≤ K) (hL0 : 0 < L)
    (ht : tr (pd m Ps Qs) L = t) (hd : det (pd m Ps Qs) L = d)
    (hf : ∀ n, K ≤ n → f n = t * f (n - L) - d * f (n - L2))
    (h0 : ∀ n, n < K → f n = sol (pd m Ps Qs) u0 u1 (n + s)) (n : ℕ) :
    f n = sol (pd m Ps Qs) u0 u1 (n + s) := by
  subst hL hL2 ht hd
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n K with hn | hn
    · exact h0 n hn
    · rw [hf n hn, ih (n - Ps.length) (by omega), ih (n - 2 * Ps.length) (by omega)]
      have h := period_rec (pd_period m Ps Qs) (isSol_sol (u0 := u0) (u1 := u1)) (n - 2 * Ps.length + s)
      rw [show n - 2 * Ps.length + s + 2 * Ps.length = n + s by omega,
        show n - 2 * Ps.length + s + Ps.length = n - Ps.length + s by omega] at h
      rw [h]

/-- A sequence of period `L` from `K - L` on equals the terms of `√D` everywhere when it does below `K`. -/
theorem eq_terms {m : ℤ} {Ps Qs : List ℤ} {f : ℕ → ℤ} {K L : ℕ} (hL : Ps.length = L) (hK : L + 1 ≤ K) (hL0 : 0 < L)
    (hf : ∀ n, K ≤ n → f n = f (n - L)) (h0 : ∀ n, n < K → f n = if n = 0 then m else pd m Ps Qs (n - 1))
    (n : ℕ) : f n = if n = 0 then m else pd m Ps Qs (n - 1) := by
  subst hL
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n K with hn | hn
    · exact h0 n hn
    · rw [hf n hn, ih (n - Ps.length) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show n - 1 = n - Ps.length - 1 + Ps.length by omega, pd_period]

/-! ## Values of programs -/

/-- The values `ogf num den 0, ..., ogf num den (n - 1)`, by structural recursion. -/
def ogfVals (num den : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => ogfVals num den n ++
      [num.getD n 0 - ((List.range n).map fun i => den.getD (n - i) 0 * (ogfVals num den n).getD i 0).sum]

theorem ogfVals_length (num den : List ℤ) (n : ℕ) : (ogfVals num den n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ogfVals, ih]

private theorem sum_range_list (f : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem ogfVals_getD (num den : List ℤ) (n : ℕ) :
    ∀ i, i < n → (ogfVals num den n).getD i 0 = SequenceMachineLib.ogf num den i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hl := ogfVals_length num den n
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · rw [ogfVals, List.getD_append _ _ _ _ (by omega), ih i h]
    · subst h
      rw [ogfVals, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, List.getD_cons_zero,
        SequenceMachineLib.ogf_apply num den i, sum_range_list]
      congr 2
      refine List.map_congr_left fun j hj => ?_
      rw [ih j (List.mem_range.mp hj)]

/-- The value of an `ogf` program, computed. -/
theorem ogf_eq_vals (num den : List ℤ) (n : ℕ) :
    SequenceMachineLib.ogf num den n = (ogfVals num den (n + 1)).getD n 0 :=
  (ogfVals_getD num den (n + 1) n (by omega)).symm

/-- The first values of a `rec` program are its seeds. -/
theorem rec_eq_seed {α : Type} [Zero α] (seeds : List α) (step : ℕ → (ℕ → α) → α) {n : ℕ}
    (h : n < seeds.length) : SequenceMachineLib.rec seeds step n = seeds.getD n 0 := by
  rw [SequenceMachineLib.rec_of_lt _ _ h, List.getD_eq_getElem]

end SequenceProof.SqrtCF

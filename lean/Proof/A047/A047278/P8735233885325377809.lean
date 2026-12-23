import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=4, a(3)=2` -/
theorem A047278.P8735233885325377809.correct : A047278.P8735233885325377809.Spec := by
  have h0 : P8735233885325377809.f1 0 = 1 := by
    simp [P8735233885325377809.f1, SequenceMachineLib.rec_of_lt]
  have h1 : P8735233885325377809.f1 1 = 1 := by
    simp [P8735233885325377809.f1, SequenceMachineLib.rec_of_lt]
  have h2 : P8735233885325377809.f1 2 = 4 := by
    simp [P8735233885325377809.f1, SequenceMachineLib.rec_of_lt]
  have h3 : P8735233885325377809.f1 3 = 2 := by
    simp [P8735233885325377809.f1, SequenceMachineLib.rec_of_lt]
  have hf : ∀ m : ℕ, P8735233885325377809.f1 m =
      if m = 0 then 1 else if m % 3 = 0 then 2 else if m % 3 = 1 then 1 else 4 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [h0, h1, h2, h3]
      · have hm4 : 4 ≤ m := by omega
        have hlt : m - 3 < m := by omega
        have hlen : ([1, 1, 4, 2] : List ℕ).length ≤ m := by
          simp
          omega
        have hrec : P8735233885325377809.f1 m =
            P8735233885325377809.f1 (m - 3) := by
          have h := SequenceMachineLib.rec_of_le (n := m)
            [1, 1, 4, 2] (fun n f => f (n - 3)) hlen
          simpa [P8735233885325377809.f1, hlt] using h
        rw [hrec, ih (m - 3) (by omega)]
        have hne1 : m ≠ 0 := by omega
        have hne2 : m - 3 ≠ 0 := by omega
        have hmod : (m - 3) % 3 = m % 3 := by omega
        simp [hne1, hne2, hmod]
  have ha : ∀ n : ℕ, P8735233885325377809.a n =
      7 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 2 else 6) := by
    intro n
    induction n with
    | zero => simp [P8735233885325377809.a, Finset.sum_range_succ, h0]
    | succ n ih =>
      have hsum : P8735233885325377809.a (n + 1) =
          P8735233885325377809.a n + P8735233885325377809.f1 (n + 1) := by
        simp [P8735233885325377809.a, Finset.sum_range_succ]
      have hf' : P8735233885325377809.f1 (n + 1) =
          if (n + 1) % 3 = 0 then 2 else if (n + 1) % 3 = 1 then 1 else 4 := by
        rw [hf (n + 1)]
        simp
      rw [hsum, ih, hf']
      have hmodcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmodcases with h | h | h
      · have hs : (n + 1) % 3 = 1 := by omega
        have hd : (n + 1) / 3 = n / 3 := by omega
        simp [h, hs, hd] <;> omega
      · have hs : (n + 1) % 3 = 2 := by omega
        have hd : (n + 1) / 3 = n / 3 := by omega
        simp [h, hs, hd] <;> omega
      · have hs : (n + 1) % 3 = 0 := by omega
        have hd : (n + 1) / 3 = n / 3 + 1 := by omega
        simp [h, hs, hd] <;> omega
  have hcos_per : ∀ (q : ℕ) (x : ℝ),
      Real.cos (x + (q : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro q
    induction q with
    | zero =>
      intro x
      simp
    | succ q ih =>
      intro x
      push_cast
      have e : x + ((q : ℝ) + 1) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (q : ℕ) (x : ℝ),
      Real.sin (x + (q : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro q
    induction q with
    | zero =>
      intro x
      simp
    | succ q ih =>
      intro x
      push_cast
      have e : x + ((q : ℝ) + 1) * (2 * Real.pi) =
          (x + (q : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [e, Real.sin_add_two_pi, ih]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos43 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have e : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [e, Real.sin_add_pi, Real.sin_pi_div_three]
  have hround : ∀ K : ℕ, SequenceMachineLib.roundAway (K : ℝ) = (K : ℤ) := by
    intro K
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity : (0 : ℝ) ≤ (K : ℝ))]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  intro n
  have hmodcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmodcases with h | h | h
  · have ha' : P8735233885325377809.a n = 7 * (n / 3) + 1 := by
      rw [ha n]
      simp [h]
    have hn_eq : n = 3 * (n / 3) := by omega
    have hnR : (n : ℝ) = 3 * (((n / 3 : ℕ)) : ℝ) := by exact_mod_cast hn_eq
    have hang : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi / 3 + (((n / 3 : ℕ)) : ℝ) * (2 * Real.pi) := by
      rw [hnR]
      ring
    have hE : A047278.P9168122148482022948.a n =
        (((7 * (n / 3) + 1 : ℕ)) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hang, hcos_per, hsin_per, hcos23, hsin23]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
        rw [← pow_two, Real.sq_sqrt (by norm_num)]
      have hterm : 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
        calc 4 * Real.sqrt 3 * (Real.sqrt 3 / 2) =
            2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
        _ = 6 := by rw [hs]; norm_num
      rw [hterm, hnR]
      push_cast
      ring
    rw [ha']
    unfold A047278
    rw [show n + 1 - 1 = n by omega, hE, hround]
  · have ha' : P8735233885325377809.a n = 7 * (n / 3) + 2 := by
      rw [ha n]
      simp [h]
    have hn_eq : n = 3 * (n / 3) + 1 := by omega
    have hnR : (n : ℝ) = 3 * (((n / 3 : ℕ)) : ℝ) + 1 := by exact_mod_cast hn_eq
    have hang : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
        4 * Real.pi / 3 + (((n / 3 : ℕ)) : ℝ) * (2 * Real.pi) := by
      rw [hnR]
      ring
    have hE : A047278.P9168122148482022948.a n =
        (((7 * (n / 3) + 2 : ℕ)) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hang, hcos_per, hsin_per, hcos43, hsin43]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := by
        rw [← pow_two, Real.sq_sqrt (by norm_num)]
      have hterm : 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
        calc 4 * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
            -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
        _ = -6 := by rw [hs]; norm_num
      rw [hterm, hnR]
      push_cast
      ring
    rw [ha']
    unfold A047278
    rw [show n + 1 - 1 = n by omega, hE, hround]
  · have ha' : P8735233885325377809.a n = 7 * (n / 3) + 6 := by
      rw [ha n]
      simp [h]
    have hn_eq : n = 3 * (n / 3) + 2 := by omega
    have hnR : (n : ℝ) = 3 * (((n / 3 : ℕ)) : ℝ) + 2 := by exact_mod_cast hn_eq
    have hang : 2 * ((n : ℝ) + 1) * Real.pi / 3 =
        2 * Real.pi + (((n / 3 : ℕ)) : ℝ) * (2 * Real.pi) := by
      rw [hnR]
      ring
    have hE : A047278.P9168122148482022948.a n =
        (((7 * (n / 3) + 6 : ℕ)) : ℝ) := by
      simp only [A047278.P9168122148482022948.a, SequenceMachineLib.memo_apply]
      push_cast
      rw [hang, hcos_per, hsin_per, Real.cos_two_pi, Real.sin_two_pi, hnR]
      push_cast
      ring
    rw [ha']
    unfold A047278
    rw [show n + 1 - 1 = n by omega, hE, hround]

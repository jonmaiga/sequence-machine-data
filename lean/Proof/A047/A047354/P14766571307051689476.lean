import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2*n, a(n-3))]-n` with `a(0)=0, a(1)=2, a(2)=2` -/
theorem A047354.P14766571307051689476.correct : A047354.P14766571307051689476.Spec := by
  have hf0 : P14766571307051689476.f1 0 = 0 := by
    unfold P14766571307051689476.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf1 : P14766571307051689476.f1 1 = 2 := by
    unfold P14766571307051689476.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf2 : P14766571307051689476.f1 2 = 2 := by
    unfold P14766571307051689476.f1
    rw [SequenceMachineLib.rec_of_lt _ _ (by simp)]
    decide
  have hf_step : ∀ n : ℕ, 3 ≤ n →
      P14766571307051689476.f1 n = Nat.gcd (2 * n) (P14766571307051689476.f1 (n - 3)) := by
    intro n hn
    unfold P14766571307051689476.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [show n - 3 < n by omega]
  have hf_char : ∀ n : ℕ, P14766571307051689476.f1 n =
      if n = 0 then 0 else if n % 3 = 0 then 6 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnlt : n < 3
      · interval_cases n <;> simp [hf0, hf1, hf2]
      · have hn3 : 3 ≤ n := by omega
        rw [hf_step n hn3, ih (n - 3) (by omega)]
        by_cases hmod : n % 3 = 0
        · by_cases hn3eq : n = 3
          · subst hn3eq
            decide
          · have hne : n - 3 ≠ 0 := by omega
            have hmod3 : (n - 3) % 3 = 0 := by omega
            have hdvd : 6 ∣ 2 * n := ⟨n / 3, by omega⟩
            have hgcd : Nat.gcd (2 * n) 6 = 6 :=
              dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hdvd (dvd_refl _))
            simp [hne, hmod3, show n ≠ 0 by omega, hmod, hgcd]
        · have hne : n - 3 ≠ 0 := by omega
          have hmod3 : (n - 3) % 3 ≠ 0 := by omega
          have hdvd : 2 ∣ 2 * n := ⟨n, by ring⟩
          have hgcd : Nat.gcd (2 * n) 2 = 2 :=
            dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd hdvd (dvd_refl _))
          simp [hne, hmod3, show n ≠ 0 by omega, hmod, hgcd]
  have hf_a : ∀ k : ℕ, P14766571307051689476.f1 (3 * k + 1) = 2 := by
    intro k
    rw [hf_char]
    simp [show 3 * k + 1 ≠ 0 by omega, show (3 * k + 1) % 3 ≠ 0 by omega]
  have hf_b : ∀ k : ℕ, P14766571307051689476.f1 (3 * k + 2) = 2 := by
    intro k
    rw [hf_char]
    simp [show 3 * k + 2 ≠ 0 by omega, show (3 * k + 2) % 3 ≠ 0 by omega]
  have hf_c : ∀ k : ℕ, P14766571307051689476.f1 (3 * k + 3) = 6 := by
    intro k
    rw [hf_char]
    simp [show 3 * k + 3 ≠ 0 by omega, show (3 * k + 3) % 3 = 0 by omega]
  have ha0 : P14766571307051689476.a 0 = 0 := by
    simp [P14766571307051689476.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0]
  have ha1 : P14766571307051689476.a 1 = 1 := by
    simp [P14766571307051689476.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P14766571307051689476.a 2 = 2 := by
    simp [P14766571307051689476.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2]
  have hsum_succ : ∀ m : ℕ, P14766571307051689476.a (m + 1) =
      P14766571307051689476.a m + (P14766571307051689476.f1 (m + 1) : ℤ) - 1 := by
    intro m
    simp only [P14766571307051689476.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    push_cast
    ring
  have hP3 : ∀ k : ℕ, P14766571307051689476.a (3 * k) = 7 * (k : ℤ) ∧
      P14766571307051689476.a (3 * k + 1) = 7 * (k : ℤ) + 1 ∧
      P14766571307051689476.a (3 * k + 2) = 7 * (k : ℤ) + 2 := by
    intro k
    induction k with
    | zero => simp [ha0, ha1, ha2]
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have hv3 : P14766571307051689476.a (3 * (k + 1)) = 7 * (k : ℤ) + 7 := by
        have h := hsum_succ (3 * k + 2)
        rw [show 3 * k + 2 + 1 = 3 * k + 3 by ring, hf_c k] at h
        rw [show 3 * (k + 1) = 3 * k + 3 by ring]
        push_cast at h
        linarith
      have hv1 : P14766571307051689476.a (3 * (k + 1) + 1) = 7 * (k : ℤ) + 8 := by
        have h := hsum_succ (3 * (k + 1))
        rw [hf_a (k + 1)] at h
        push_cast at h
        linarith
      have hv2 : P14766571307051689476.a (3 * (k + 1) + 2) = 7 * (k : ℤ) + 9 := by
        have h := hsum_succ (3 * (k + 1) + 1)
        rw [show 3 * (k + 1) + 1 + 1 = 3 * (k + 1) + 2 by ring, hf_b (k + 1)] at h
        push_cast at h
        linarith
      refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith
  have hcos_per : ∀ (k : ℕ) (x : ℝ),
      Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have harg : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [harg, Real.cos_add_two_pi, ih]
  have hsin_per : ∀ (k : ℕ) (x : ℝ),
      Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have harg : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast
        ring
      rw [harg, Real.sin_add_two_pi, ih]
  have hround_int : ∀ z : ℤ, 0 ≤ z → SequenceMachineLib.roundAway (z : ℝ) = z := by
    intro z hz
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by exact_mod_cast hz : (0 : ℝ) ≤ (z : ℝ))]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hBform : ∀ n : ℕ, A047354.P2490861339891534541.a n =
      ((21 * ((n : ℝ) + 1) - 33) -
        12 * Real.cos (2 * ((n : ℝ) + 1) * Real.pi / 3) +
        4 * Real.sqrt 3 * Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3)) / 9 := by
    intro n
    unfold A047354.P2490861339891534541.a
    simp only [SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hB0k : ∀ k : ℕ, A047354.P2490861339891534541.a (3 * k) = 7 * (k : ℝ) := by
    intro k
    rw [hBform]
    push_cast
    have hθ : 2 * (3 * (k : ℝ) + 1) * Real.pi / 3 =
        (Real.pi - Real.pi / 3) + (k : ℝ) * (2 * Real.pi) := by ring
    have hcos : Real.cos (2 * (3 * (k : ℝ) + 1) * Real.pi / 3) = -1 / 2 := by
      rw [hθ, hcos_per, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hsin : Real.sin (2 * (3 * (k : ℝ) + 1) * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [hθ, hsin_per, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin]
    have hs2 : (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 6 := by
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc (4 : ℝ) * Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
        _ = 6 := by rw [hs]; norm_num
    rw [hs2]
    ring
  have hB1k : ∀ k : ℕ, A047354.P2490861339891534541.a (3 * k + 1) =
      7 * (k : ℝ) + 1 := by
    intro k
    rw [hBform]
    push_cast
    have hθ : 2 * (3 * (k : ℝ) + 1 + 1) * Real.pi / 3 =
        (Real.pi / 3 + Real.pi) + (k : ℝ) * (2 * Real.pi) := by ring
    have hcos : Real.cos (2 * (3 * (k : ℝ) + 1 + 1) * Real.pi / 3) = -1 / 2 := by
      rw [hθ, hcos_per, Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    have hsin : Real.sin (2 * (3 * (k : ℝ) + 1 + 1) * Real.pi / 3) =
        -(Real.sqrt 3 / 2) := by
      rw [hθ, hsin_per, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [hcos, hsin]
    have hs2 : (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) = -6 := by
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc (4 : ℝ) * Real.sqrt 3 * (-(Real.sqrt 3 / 2)) =
            -(2 * (Real.sqrt 3 * Real.sqrt 3)) := by ring
        _ = -6 := by rw [hs]; norm_num
    rw [hs2]
    ring
  have hB2k : ∀ k : ℕ, A047354.P2490861339891534541.a (3 * k + 2) =
      7 * (k : ℝ) + 2 := by
    intro k
    rw [hBform]
    push_cast
    have hθ : 2 * (3 * (k : ℝ) + 2 + 1) * Real.pi / 3 =
        0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    have hcos : Real.cos (2 * (3 * (k : ℝ) + 2 + 1) * Real.pi / 3) = 1 := by
      rw [hθ, hcos_per]
      exact Real.cos_zero
    have hsin : Real.sin (2 * (3 * (k : ℝ) + 2 + 1) * Real.pi / 3) = 0 := by
      rw [hθ, hsin_per]
      exact Real.sin_zero
    rw [hcos, hsin]
    ring
  intro n
  by_cases hmod0 : n % 3 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    subst hk
    have hL := (hP3 k).1
    show P14766571307051689476.a (3 * k) = A047354 (3 * k + 1)
    unfold A047354
    simp only [Nat.add_sub_cancel]
    rw [hB0k k]
    have heq : (7 * (k : ℝ)) = ((7 * (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [heq, hround_int _ (by positivity)]
    exact hL
  · by_cases hmod1 : n % 3 = 1
    · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
      subst hk
      have hL := (hP3 k).2.1
      show P14766571307051689476.a (3 * k + 1) = A047354 (3 * k + 1 + 1)
      unfold A047354
      simp only [Nat.add_sub_cancel]
      rw [hB1k k]
      have heq : (7 * (k : ℝ) + 1) = ((7 * (k : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq, hround_int _ (by positivity)]
      exact hL
    · have hmod2 : n % 3 = 2 := by omega
      obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
      subst hk
      have hL := (hP3 k).2.2
      show P14766571307051689476.a (3 * k + 2) = A047354 (3 * k + 2 + 1)
      unfold A047354
      simp only [Nat.add_sub_cancel]
      rw [hB2k k]
      have heq : (7 * (k : ℝ) + 2) = ((7 * (k : ℤ) + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [heq, hround_int _ (by positivity)]
      exact hL

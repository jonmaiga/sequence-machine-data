import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, C(n, 2))]-1` -/
theorem A047323.P8192723162036720724.correct : A047323.P8192723162036720724.Spec := by
  have hmodC : ∀ j : ℕ, Nat.choose j 2 % 3 = if j % 3 = 2 then 1 else 0 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have hchoose : Nat.choose (j + 1) 2 = j + Nat.choose j 2 := by
        have h := Nat.choose_succ_succ j 1
        rw [Nat.choose_one_right] at h
        exact h
      rw [hchoose]
      have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
        have hlt := Nat.mod_lt j (show 0 < 3 by norm_num)
        omega
      rcases hr with hr | hr | hr
      · have ih0 : Nat.choose j 2 % 3 = 0 := by simpa [hr] using ih
        rw [if_neg (by omega)]
        omega
      · have ih0 : Nat.choose j 2 % 3 = 0 := by simpa [hr] using ih
        rw [if_pos (by omega)]
        omega
      · have ih1 : Nat.choose j 2 % 3 = 1 := by simpa [hr] using ih
        rw [if_neg (by omega)]
        omega
  have hf_form : ∀ j : ℕ, P8192723162036720724.f1 j =
      if j % 3 = 2 then 1 else 3 := by
    intro j
    have hC := hmodC j
    by_cases hj : j % 3 = 2
    · have hC1 : Nat.choose j 2 % 3 = 1 := by simpa [hj] using hC
      simp only [P8192723162036720724.f1, SequenceMachineLib.memo_apply]
      rw [if_pos hj, Nat.gcd_rec, hC1]
      decide
    · have hC0 : Nat.choose j 2 % 3 = 0 := by simpa [hj] using hC
      simp only [P8192723162036720724.f1, SequenceMachineLib.memo_apply]
      rw [if_neg hj, Nat.gcd_rec, hC0]
      decide
  have hf_period : ∀ n : ℕ, 3 ≤ n →
      P8192723162036720724.f1 n = P8192723162036720724.f1 (n - 3) := by
    intro n hn
    rw [hf_form n, hf_form (n - 3)]
    have hmod : n % 3 = (n - 3) % 3 := by omega
    rw [hmod]
  have hf0 : P8192723162036720724.f1 0 = 3 := by simp [hf_form 0]
  have hf1 : P8192723162036720724.f1 1 = 3 := by simp [hf_form 1]
  have hf2 : P8192723162036720724.f1 2 = 1 := by simp [hf_form 2]
  have hf3 : P8192723162036720724.f1 3 = 3 := by simp [hf_form 3]
  have ha_succ : ∀ m : ℕ, P8192723162036720724.a (m + 1) =
      P8192723162036720724.a m + (P8192723162036720724.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P8192723162036720724.a, SequenceMachineLib.memo_apply]
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    push_cast
    ring
  have hP0 : P8192723162036720724.a 0 = 2 := by
    simp only [P8192723162036720724.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have hP1 : P8192723162036720724.a 1 = 5 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ha_succ 0, hP0, hf1]
    norm_num
  have hP2 : P8192723162036720724.a 2 = 6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ha_succ 1, hP1, hf2]
    norm_num
  have hP3 : P8192723162036720724.a 3 = 9 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ha_succ 2, hP2, hf3]
    norm_num
  have hB0 : P3537083881865610159.a 0 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simp only [P3537083881865610159.a]
    rw [h]
    simp
  have hB1 : P3537083881865610159.a 1 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simp only [P3537083881865610159.a]
    rw [h]
    simp
  have hB2 : P3537083881865610159.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simp only [P3537083881865610159.a]
    rw [h]
    simp
  have hB3 : P3537083881865610159.a 3 = 9 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simp only [P3537083881865610159.a]
    rw [h]
    simp
  have hBstep : ∀ n : ℕ, 4 ≤ n → P3537083881865610159.a n =
      P3537083881865610159.a (n - 1) + P3537083881865610159.a (n - 3) -
        P3537083881865610159.a (n - 4) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n (by simpa using hn)
    simp only [P3537083881865610159.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega,
      show n - 4 < n by omega]
  have hPlt : ∀ n : ℕ, n < 4 → P8192723162036720724.a n =
      P3537083881865610159.a n := by
    intro n hn
    have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hP0, hB0]
    · rw [hP1, hB1]
    · rw [hP2, hB2]
    · rw [hP3, hB3]
  have hmain : ∀ n : ℕ, P8192723162036720724.a n =
      P3537083881865610159.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn4 : n < 4
    · exact hPlt n hn4
    · have hn4' : 4 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih3 := ih (n - 3) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have hBn := hBstep n hn4'
      have hPn : P8192723162036720724.a n = P8192723162036720724.a (n - 1) +
          (P8192723162036720724.f1 n : ℤ) := by
        have h := ha_succ (n - 1)
        rw [show n - 1 + 1 = n by omega] at h
        exact h
      have hPm3 : P8192723162036720724.a (n - 3) =
          P8192723162036720724.a (n - 4) +
            (P8192723162036720724.f1 (n - 3) : ℤ) := by
        have h := ha_succ (n - 4)
        rw [show n - 4 + 1 = n - 3 by omega] at h
        exact h
      have hfZ : (P8192723162036720724.f1 n : ℤ) =
          (P8192723162036720724.f1 (n - 3) : ℤ) := by
        exact_mod_cast hf_period n (by omega)
      rw [hPn, hBn]
      linarith
  intro n
  simp only [A047323]
  rw [show n + 1 - 1 = n by omega]
  exact hmain n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, C(n, 2))]-1` -/
theorem A047251.P16558091629896737552.correct : A047251.P16558091629896737552.Spec := by
  have hstepchoose : ∀ t : ℕ, Nat.choose (t + 1) 2 = Nat.choose t 2 + t := by
    intro t
    have h := Nat.choose_succ_succ t 1
    have h2 : Nat.choose (t + 1) 2 = t + Nat.choose t 2 := by simpa using h
    omega
  have hf4 : ∀ m : ℕ, P16558091629896737552.f1 (m + 4) = P16558091629896737552.f1 m := by
    intro m
    have hmod : Nat.choose (m + 4) 2 % 2 = Nat.choose m 2 % 2 := by
      have e4 := hstepchoose (m + 3)
      have e3 := hstepchoose (m + 2)
      have e2 := hstepchoose (m + 1)
      have e1 := hstepchoose m
      rw [show m + 3 + 1 = m + 4 by omega] at e4
      rw [show m + 2 + 1 = m + 3 by omega] at e3
      rw [show m + 1 + 1 = m + 2 by omega] at e2
      omega
    simp only [P16558091629896737552.f1, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec 2 (Nat.choose (m + 4) 2), Nat.gcd_rec 2 (Nat.choose m 2), hmod]
  have hblock : ∀ k : ℕ, P16558091629896737552.f1 (4 * k) = 2 ∧
      P16558091629896737552.f1 (4 * k + 1) = 2 ∧
      P16558091629896737552.f1 (4 * k + 2) = 1 ∧
      P16558091629896737552.f1 (4 * k + 3) = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show P16558091629896737552.f1 0 = 2
        simp only [P16558091629896737552.f1, SequenceMachineLib.memo_apply]
        decide
      · show P16558091629896737552.f1 1 = 2
        simp only [P16558091629896737552.f1, SequenceMachineLib.memo_apply]
        decide
      · show P16558091629896737552.f1 2 = 1
        simp only [P16558091629896737552.f1, SequenceMachineLib.memo_apply]
        decide
      · show P16558091629896737552.f1 3 = 1
        simp only [P16558091629896737552.f1, SequenceMachineLib.memo_apply]
        decide
    | succ k ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k + 1) = (4 * k) + 4 by ring, hf4]
        exact ih.1
      · rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, hf4]
        exact ih.2.1
      · rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by ring, hf4]
        exact ih.2.2.1
      · rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by ring, hf4]
        exact ih.2.2.2
  have hfs0 : P16558091629896737552.f1 0 = 2 := by simpa using (hblock 0).1
  have hfs1 : P16558091629896737552.f1 1 = 2 := by simpa using (hblock 0).2.1
  have hfs2 : P16558091629896737552.f1 2 = 1 := by simpa using (hblock 0).2.2.1
  have hfs3 : P16558091629896737552.f1 3 = 1 := by simpa using (hblock 0).2.2.2
  have hf0 : ∀ j : ℕ, j % 4 = 0 → P16558091629896737552.f1 j = 2 := by
    intro j hj
    have hjeq : j = 4 * (j / 4) + j % 4 := by omega
    rw [hjeq, hj]
    exact (hblock (j / 4)).1
  have hf1 : ∀ j : ℕ, j % 4 = 1 → P16558091629896737552.f1 j = 2 := by
    intro j hj
    have hjeq : j = 4 * (j / 4) + j % 4 := by omega
    rw [hjeq, hj]
    exact (hblock (j / 4)).2.1
  have hf2 : ∀ j : ℕ, j % 4 = 2 → P16558091629896737552.f1 j = 1 := by
    intro j hj
    have hjeq : j = 4 * (j / 4) + j % 4 := by omega
    rw [hjeq, hj]
    exact (hblock (j / 4)).2.2.1
  have hf3 : ∀ j : ℕ, j % 4 = 3 → P16558091629896737552.f1 j = 1 := by
    intro j hj
    have hjeq : j = 4 * (j / 4) + j % 4 := by omega
    rw [hjeq, hj]
    exact (hblock (j / 4)).2.2.2
  have ha_succ : ∀ m : ℕ, P16558091629896737552.a (m + 1) =
      P16558091629896737552.a m + (P16558091629896737552.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P16558091629896737552.a, SequenceMachineLib.memo_apply]
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    push_cast
    ring
  have ha_diff : ∀ t : ℕ, 1 ≤ t → P16558091629896737552.a t =
      P16558091629896737552.a (t - 1) + (P16558091629896737552.f1 t : ℤ) := by
    intro t ht
    have h := ha_succ (t - 1)
    rwa [show t - 1 + 1 = t by omega] at h
  have ha0 : P16558091629896737552.a 0 = 1 := by
    simp [P16558091629896737552.a, hfs0]
  have ha1 : P16558091629896737552.a 1 = 3 := by
    simpa [ha0, hfs1] using ha_succ 0
  have ha2 : P16558091629896737552.a 2 = 4 := by
    simpa [ha1, hfs2] using ha_succ 1
  have ha3 : P16558091629896737552.a 3 = 5 := by
    simpa [ha2, hfs3] using ha_succ 2
  have hB0 : P12400982931357912050.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 0 (by decide)
    simp only [P12400982931357912050.a]
    rw [h]
    simp
  have hB1 : P12400982931357912050.a 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 1 (by decide)
    simp only [P12400982931357912050.a]
    rw [h]
    simp
  have hB2 : P12400982931357912050.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 2 (by decide)
    simp only [P12400982931357912050.a]
    rw [h]
    simp
  have hB3 : P12400982931357912050.a 3 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) 3 (by decide)
    simp only [P12400982931357912050.a]
    rw [h]
    simp
  have hBstep : ∀ n : ℕ, 4 ≤ n → P12400982931357912050.a n =
      2 * P12400982931357912050.a (n - 1) - 2 * P12400982931357912050.a (n - 2) +
      2 * P12400982931357912050.a (n - 3) - P12400982931357912050.a (n - 4) := by
    intro n hn
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) n (by simpa using hn)
    simp only [P12400982931357912050.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 2 < n by omega,
      show n - 3 < n by omega, show n - 4 < n by omega]
  have hmain : ∀ n : ℕ, P16558091629896737552.a n = P12400982931357912050.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn4 : n < 4
    · interval_cases n
      · rw [ha0, hB0]
      · rw [ha1, hB1]
      · rw [ha2, hB2]
      · rw [ha3, hB3]
    · have hn4' : 4 ≤ n := by omega
      have hBrec := hBstep n hn4'
      have d1 := ha_diff n (by omega)
      have d2 := ha_diff (n - 1) (by omega)
      have d3 := ha_diff (n - 2) (by omega)
      have d4 := ha_diff (n - 3) (by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at d2
      rw [show n - 2 - 1 = n - 3 by omega] at d3
      rw [show n - 3 - 1 = n - 4 by omega] at d4
      have hAlt : (P16558091629896737552.f1 n : ℤ) -
          (P16558091629896737552.f1 (n - 1) : ℤ) +
          (P16558091629896737552.f1 (n - 2) : ℤ) -
          (P16558091629896737552.f1 (n - 3) : ℤ) = 0 := by
        have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hcases with h | h | h | h
        · rw [hf0 n h, hf3 (n - 1) (by omega), hf2 (n - 2) (by omega),
            hf1 (n - 3) (by omega)]
          norm_num
        · rw [hf1 n h, hf0 (n - 1) (by omega), hf3 (n - 2) (by omega),
            hf2 (n - 3) (by omega)]
          norm_num
        · rw [hf2 n h, hf1 (n - 1) (by omega), hf0 (n - 2) (by omega),
            hf3 (n - 3) (by omega)]
          norm_num
        · rw [hf3 n h, hf2 (n - 1) (by omega), hf1 (n - 2) (by omega),
            hf0 (n - 3) (by omega)]
          norm_num
      have hLrec : P16558091629896737552.a n =
          2 * P16558091629896737552.a (n - 1) - 2 * P16558091629896737552.a (n - 2) +
          2 * P16558091629896737552.a (n - 3) - P16558091629896737552.a (n - 4) := by
        linarith [d1, d2, d3, d4, hAlt]
      rw [hLrec, hBrec, ih (n - 1) (by omega), ih (n - 2) (by omega),
        ih (n - 3) (by omega), ih (n - 4) (by omega)]
  intro n
  simp only [A047251, Nat.add_sub_cancel]
  exact hmain n

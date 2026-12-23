import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(1-n, 4))]+n` -/
theorem A047297.P17042979916094957216.correct : A047297.P17042979916094957216.Spec := by
  have hgcd_cases : ∀ m : ℕ, Nat.gcd m 4 = 1 ∨ Nat.gcd m 4 = 2 ∨ Nat.gcd m 4 = 4 := by
    intro m
    have h1 : Nat.gcd m 4 ∣ 4 := Nat.gcd_dvd_right m 4
    have hle : Nat.gcd m 4 ≤ 4 := Nat.le_of_dvd (by norm_num) h1
    have hpos : 0 < Nat.gcd m 4 := by
      by_contra hcon
      push_neg at hcon
      have hz : Nat.gcd m 4 = 0 := by omega
      rw [hz] at h1
      simp at h1
    have hcases : Nat.gcd m 4 = 0 ∨ Nat.gcd m 4 = 1 ∨ Nat.gcd m 4 = 2 ∨
        Nat.gcd m 4 = 3 ∨ Nat.gcd m 4 = 4 := by omega
    rcases hcases with h | h | h | h | h
    · exfalso; omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h] at h1; norm_num at h1
    · exact Or.inr (Or.inr h)
  have hgcd0 : ∀ m : ℕ, m % 4 = 0 → Nat.gcd m 4 = 4 := by
    intro m hm
    apply Nat.dvd_antisymm (Nat.gcd_dvd_right m 4)
    apply Nat.dvd_gcd
    · exact ⟨m / 4, by omega⟩
    · exact dvd_refl 4
  have hgcd1 : ∀ m : ℕ, m % 4 = 1 → Nat.gcd m 4 = 1 := by
    intro m hm
    rcases hgcd_cases m with h | h | h
    · exact h
    · exfalso
      have hdvd := Nat.gcd_dvd_left m 4
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exfalso
      have hdvd := Nat.gcd_dvd_left m 4
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
  have hgcd2 : ∀ m : ℕ, m % 4 = 2 → Nat.gcd m 4 = 2 := by
    intro m hm
    rcases hgcd_cases m with h | h | h
    · exfalso
      have h2m : 2 ∣ m := ⟨m / 2, by omega⟩
      have hdvd : 2 ∣ Nat.gcd m 4 := Nat.dvd_gcd h2m ⟨2, by norm_num⟩
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact h
    · exfalso
      have hdvd := Nat.gcd_dvd_left m 4
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
  have hgcd3 : ∀ m : ℕ, m % 4 = 3 → Nat.gcd m 4 = 1 := by
    intro m hm
    rcases hgcd_cases m with h | h | h
    · exact h
    · exfalso
      have hdvd := Nat.gcd_dvd_left m 4
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exfalso
      have hdvd := Nat.gcd_dvd_left m 4
      rw [h] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h, Real.logb_pow, Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    norm_num
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)
  have hf : ∀ j : ℕ, A047297.P17042979916094957216.f1 j =
      if j % 4 = 1 then (2 : ℝ) else if j % 4 = 3 then 1 else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hg : Int.gcd (1 - ((0 : ℕ) : ℤ)) 4 = 1 := by decide
      simp [A047297.P17042979916094957216.f1, hg]
    · have hj1 : 1 ≤ j := by omega
      have hcast : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      have habs : Int.natAbs (1 - (j : ℤ)) = j - 1 := by
        have he : (1 - (j : ℤ)) = -(((j - 1 : ℕ) : ℤ)) := by
          rw [hcast]; ring
        rw [he]; simp
      have hnat : Int.gcd (1 - (j : ℤ)) 4 = Nat.gcd (j - 1) 4 := by
        show Nat.gcd (Int.natAbs (1 - (j : ℤ))) (Int.natAbs (4 : ℤ)) =
          Nat.gcd (j - 1) 4
        simp [habs]
      simp only [A047297.P17042979916094957216.f1, SequenceMachineLib.memo_apply]
      rw [hnat]
      have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hcases with hc | hc | hc | hc
      · have hm : (j - 1) % 4 = 3 := by omega
        rw [hgcd3 _ hm]; simp [hc]
      · have hm : (j - 1) % 4 = 0 := by omega
        rw [hgcd0 _ hm]; simp [hc, hlog4]
      · have hm : (j - 1) % 4 = 1 := by omega
        rw [hgcd1 _ hm]; simp [hc]
      · have hm : (j - 1) % 4 = 2 := by omega
        rw [hgcd2 _ hm]; simp [hc, hlog2]
  have hA0 : A047297.P17042979916094957216.a 0 = 0 := by
    norm_num [A047297.P17042979916094957216.a, hf]
  have hA1 : A047297.P17042979916094957216.a 1 = 3 := by
    norm_num [A047297.P17042979916094957216.a, Finset.sum_range_succ, hf]
  have hA2 : A047297.P17042979916094957216.a 2 = 4 := by
    norm_num [A047297.P17042979916094957216.a, Finset.sum_range_succ, hf]
  have hA3 : A047297.P17042979916094957216.a 3 = 6 := by
    norm_num [A047297.P17042979916094957216.a, Finset.sum_range_succ, hf]
  have hA4 : A047297.P17042979916094957216.a 4 = 7 := by
    norm_num [A047297.P17042979916094957216.a, Finset.sum_range_succ, hf]
  have hb0 : A047297.P6545727981941344053.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb1 : A047297.P6545727981941344053.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb2 : A047297.P6545727981941344053.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb3 : A047297.P6545727981941344053.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hb4 : A047297.P6545727981941344053.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047297.P6545727981941344053.a] using h
  have hstep : ∀ k : ℕ, 1 ≤ k →
      A047297.P17042979916094957216.a k =
        A047297.P17042979916094957216.a (k - 1) +
          A047297.P17042979916094957216.f1 k + 1 := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    have hcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    simp only [A047297.P17042979916094957216.a, SequenceMachineLib.memo_apply,
      hk1, hcast]
    rw [Finset.sum_range_succ]
    ring
  have hfper : ∀ k : ℕ, 4 ≤ k →
      A047297.P17042979916094957216.f1 k =
        A047297.P17042979916094957216.f1 (k - 4) := by
    intro k hk
    rw [hf k, hf (k - 4)]
    have hm : (k - 4) % 4 = k % 4 := by omega
    rw [hm]
  have key : ∀ n : ℕ, A047297.P17042979916094957216.a n =
      ((A047297.P6545727981941344053.a n : ℤ) : ℝ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;>
        simp [hA0, hA1, hA2, hA3, hA4, hb0, hb1, hb2, hb3, hb4]
    · have hn5 : 5 ≤ n := by omega
      have hbrec : A047297.P6545727981941344053.a n =
          A047297.P6545727981941344053.a (n - 1) +
            A047297.P6545727981941344053.a (n - 4) -
            A047297.P6545727981941344053.a (n - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by exact hn5)
        have hlt1 : n - 1 < n := by omega
        have hlt4 : n - 4 < n := by omega
        have hlt5 : n - 5 < n := by omega
        simpa [A047297.P6545727981941344053.a, hlt1, hlt4, hlt5] using h
      have hArec : A047297.P17042979916094957216.a n =
          A047297.P17042979916094957216.a (n - 1) +
            A047297.P17042979916094957216.a (n - 4) -
            A047297.P17042979916094957216.a (n - 5) := by
        have h1 := hstep n (by omega)
        have h2 := hstep (n - 4) (by omega)
        have hkk : n - 4 - 1 = n - 5 := by omega
        rw [hkk] at h2
        rw [hfper n (by omega)] at h1
        linarith [h1, h2]
      rw [hArec, ih (n - 1) (by omega), ih (n - 4) (by omega),
        ih (n - 5) (by omega), hbrec]
      push_cast
      ring
  intro n
  simpa [A047297] using key n

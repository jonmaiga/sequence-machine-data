import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[log2(gcd(4, n))]+n` -/
theorem A047331.P2792796832636031561.correct : A047331.P2792796832636031561.Spec := by
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp [hlog2]
  have hgcd_cases : ∀ j : ℕ,
      (j % 4 = 0 → Nat.gcd 4 j = 4) ∧ (j % 4 = 1 → Nat.gcd 4 j = 1) ∧
        (j % 4 = 2 → Nat.gcd 4 j = 2) ∧ (j % 4 = 3 → Nat.gcd 4 j = 1) := by
    intro j
    have hg4 : Nat.gcd 4 j ∣ 4 := Nat.gcd_dvd_left 4 j
    have hgj : Nat.gcd 4 j ∣ j := Nat.gcd_dvd_right 4 j
    generalize hg : Nat.gcd 4 j = g
    rw [hg] at hg4 hgj
    have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) hg4
    have hpos : 0 < g := by
      rcases hg4 with ⟨c, hc⟩
      by_contra hcon
      have hz : g = 0 := by omega
      rw [hz] at hc
      simp at hc
    interval_cases g
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm
        have h4j : 4 ∣ j := by omega
        have h4g : 4 ∣ Nat.gcd 4 j := Nat.dvd_gcd (dvd_refl 4) h4j
        rw [hg] at h4g
        exfalso
        omega
      · intro _
        rfl
      · intro hm
        have h2j : 2 ∣ j := by omega
        have h2g : 2 ∣ Nat.gcd 4 j := Nat.dvd_gcd (by norm_num) h2j
        rw [hg] at h2g
        exfalso
        omega
      · intro _
        rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro hm
        have h4j : 4 ∣ j := by omega
        have h4g : 4 ∣ Nat.gcd 4 j := Nat.dvd_gcd (dvd_refl 4) h4j
        rw [hg] at h4g
        exfalso
        omega
      · intro hm
        omega
      · intro _
        rfl
      · intro hm
        omega
    · exfalso
      omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        rfl
      · intro hm
        omega
      · intro hm
        omega
      · intro hm
        omega
  have hf_def : ∀ j : ℕ,
      A047331.P2792796832636031561.f1 j =
        Real.logb 2 (Nat.gcd 4 j : ℝ) := by
    intro j
    simp [A047331.P2792796832636031561.f1]
  have hf_mod0 : ∀ j : ℕ, j % 4 = 0 →
      A047331.P2792796832636031561.f1 j = 2 := by
    intro j hm
    rw [hf_def j, (hgcd_cases j).1 hm]
    simp [hlog4]
  have hf_mod1 : ∀ j : ℕ, j % 4 = 1 →
      A047331.P2792796832636031561.f1 j = 0 := by
    intro j hm
    rw [hf_def j, (hgcd_cases j).2.1 hm]
    simp
  have hf_mod2 : ∀ j : ℕ, j % 4 = 2 →
      A047331.P2792796832636031561.f1 j = 1 := by
    intro j hm
    rw [hf_def j, (hgcd_cases j).2.2.1 hm]
    simp [hlog2]
  have hf_mod3 : ∀ j : ℕ, j % 4 = 3 →
      A047331.P2792796832636031561.f1 j = 0 := by
    intro j hm
    rw [hf_def j, (hgcd_cases j).2.2.2 hm]
    simp
  have hf_period : ∀ j : ℕ,
      A047331.P2792796832636031561.f1 (j + 4) =
        A047331.P2792796832636031561.f1 j := by
    intro j
    have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · rw [hf_mod0 (j + 4) (by omega), hf_mod0 j h]
    · rw [hf_mod1 (j + 4) (by omega), hf_mod1 j h]
    · rw [hf_mod2 (j + 4) (by omega), hf_mod2 j h]
    · rw [hf_mod3 (j + 4) (by omega), hf_mod3 j h]
  have hsucc : ∀ k : ℕ,
      A047331.P2792796832636031561.a (k + 1) =
        A047331.P2792796832636031561.a k +
          A047331.P2792796832636031561.f1 (k + 1) + 1 := by
    intro k
    have hsum := Finset.sum_range_succ
      A047331.P2792796832636031561.f1 (k + 1)
    simp only [A047331.P2792796832636031561.a,
      SequenceMachineLib.memo_apply]
    rw [hsum]
    push_cast
    ring
  have hf0v : A047331.P2792796832636031561.f1 0 = 2 :=
    hf_mod0 0 (by norm_num)
  have hf1v : A047331.P2792796832636031561.f1 1 = 0 :=
    hf_mod1 1 (by norm_num)
  have hf2v : A047331.P2792796832636031561.f1 2 = 1 :=
    hf_mod2 2 (by norm_num)
  have hf3v : A047331.P2792796832636031561.f1 3 = 0 :=
    hf_mod3 3 (by norm_num)
  have hf4v : A047331.P2792796832636031561.f1 4 = 2 :=
    hf_mod0 4 (by norm_num)
  have hPa0 : A047331.P2792796832636031561.a 0 = 2 := by
    simp only [A047331.P2792796832636031561.a,
      SequenceMachineLib.memo_apply]
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, hf0v]
    norm_num
  have hPa1 : A047331.P2792796832636031561.a 1 = 3 := by
    have h := hsucc 0
    norm_num [hPa0, hf1v] at h
    exact h
  have hPa2 : A047331.P2792796832636031561.a 2 = 5 := by
    have h := hsucc 1
    norm_num [hPa1, hf2v] at h
    exact h
  have hPa3 : A047331.P2792796832636031561.a 3 = 6 := by
    have h := hsucc 2
    norm_num [hPa2, hf3v] at h
    exact h
  have hPa4 : A047331.P2792796832636031561.a 4 = 9 := by
    have h := hsucc 3
    norm_num [hPa3, hf4v] at h
    exact h
  have hb0 : A047331.P11004458046640556631.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 0 < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb1 : A047331.P11004458046640556631.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 1 < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb2 : A047331.P11004458046640556631.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 2 < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb3 : A047331.P11004458046640556631.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 3 < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hb4 : A047331.P11004458046640556631.a 4 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show 4 < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
    simpa [A047331.P11004458046640556631.a] using h
  have hbrec : ∀ n : ℕ, 5 ≤ n →
      A047331.P11004458046640556631.a n =
        A047331.P11004458046640556631.a (n - 1) +
          A047331.P11004458046640556631.a (n - 4) -
          A047331.P11004458046640556631.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show ([2, 3, 5, 6, 9] : List ℤ).length ≤ n by simpa using hn)
    simp only [A047331.P11004458046640556631.a]
    simpa [show n - 1 < n by omega, show n - 4 < n by omega,
      show n - 5 < n by omega] using h
  have key : ∀ n : ℕ,
      A047331.P2792796832636031561.a n =
        ((A047331.P11004458046640556631.a n : ℤ) : ℝ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : n < 5
    · interval_cases n <;>
        simp [hPa0, hPa1, hPa2, hPa3, hPa4, hb0, hb1, hb2, hb3, hb4]
    · have hn5' : 5 ≤ n := by omega
      have ih1 := ih (n - 1) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have ih5 := ih (n - 5) (by omega)
      have hsucc_n :
          A047331.P2792796832636031561.a n =
            A047331.P2792796832636031561.a (n - 1) +
              A047331.P2792796832636031561.f1 n + 1 := by
        have h := hsucc (n - 1)
        rw [show n - 1 + 1 = n by omega] at h
        exact h
      have hsucc_4 :
          A047331.P2792796832636031561.a (n - 4) =
            A047331.P2792796832636031561.a (n - 5) +
              A047331.P2792796832636031561.f1 (n - 4) + 1 := by
        have h := hsucc (n - 5)
        rw [show n - 5 + 1 = n - 4 by omega] at h
        exact h
      have hfper :
          A047331.P2792796832636031561.f1 n =
            A047331.P2792796832636031561.f1 (n - 4) := by
        have h := hf_period (n - 4)
        rw [show n - 4 + 4 = n by omega] at h
        exact h
      rw [hsucc_n, ih1, hbrec n hn5']
      push_cast
      linarith [hsucc_4, ih4, ih5, hfper]
  intro n
  simp only [A047331, Nat.add_sub_cancel]
  exact key n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, (1-n)%3)]` -/
theorem A047206.P844974595116436083.correct : A047206.P844974595116436083.Spec := by
  intro n
  have hf0 : P844974595116436083.f1 0 = 1 := by
    simp only [P844974595116436083.f1, SequenceMachineLib.memo_apply]
    decide
  have hf1 : P844974595116436083.f1 1 = 2 := by
    simp only [P844974595116436083.f1, SequenceMachineLib.memo_apply]
    decide
  have hf2 : P844974595116436083.f1 2 = 1 := by
    simp only [P844974595116436083.f1, SequenceMachineLib.memo_apply]
    decide
  have hf3 : P844974595116436083.f1 3 = 2 := by
    simp only [P844974595116436083.f1, SequenceMachineLib.memo_apply]
    decide
  have hf_formula : ∀ j : ℕ, 1 ≤ j →
      P844974595116436083.f1 j = Nat.gcd 2 ((j - 1) % 3) := by
    intro j hj
    have hneg : (1 : ℤ) - (j : ℤ) = -(((j - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hnat : (Int.tmod (1 - (j : ℤ)) 3).natAbs = (j - 1) % 3 := by
      rw [hneg]
      simp
    simp only [P844974595116436083.f1, SequenceMachineLib.memo_apply]
    show Int.gcd 2 (Int.tmod (1 - (j : ℤ)) 3) = Nat.gcd 2 ((j - 1) % 3)
    simp [Int.gcd, hnat]
  have hperiod : ∀ k : ℕ, 1 ≤ k →
      P844974595116436083.f1 (k + 3) = P844974595116436083.f1 k := by
    intro k hk
    rw [hf_formula (k + 3) (by omega), hf_formula k hk]
    have hmod : ((k + 3) - 1) % 3 = (k - 1) % 3 := by omega
    rw [hmod]
  have ha_succ : ∀ m : ℕ, P844974595116436083.a (m + 1) =
      P844974595116436083.a m + P844974595116436083.f1 (m + 1) := by
    intro m
    simp only [P844974595116436083.a, SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have ha0 : P844974595116436083.a 0 = 1 := by
    have h0 : P844974595116436083.a 0 = P844974595116436083.f1 0 := by
      simp only [P844974595116436083.a, SequenceMachineLib.memo_apply]
      simp
    rw [h0, hf0]
  have ha1 : P844974595116436083.a 1 = 3 := by
    have h : P844974595116436083.a 1 =
        P844974595116436083.a 0 + P844974595116436083.f1 1 := ha_succ 0
    rw [h, ha0, hf1]
  have ha2 : P844974595116436083.a 2 = 4 := by
    have h : P844974595116436083.a 2 =
        P844974595116436083.a 1 + P844974595116436083.f1 2 := ha_succ 1
    rw [h, ha1, hf2]
  have ha3 : P844974595116436083.a 3 = 6 := by
    have h : P844974595116436083.a 3 =
        P844974595116436083.a 2 + P844974595116436083.f1 3 := ha_succ 2
    rw [h, ha2, hf3]
  have hb0 : A047206.P5264832210253127635.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(1 : ℤ), 3, 4, 6])
      (step := fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 0) (by simp)
    simp only [A047206.P5264832210253127635.a]
    simpa using h
  have hb1 : A047206.P5264832210253127635.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(1 : ℤ), 3, 4, 6])
      (step := fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 1) (by simp)
    simp only [A047206.P5264832210253127635.a]
    simpa using h
  have hb2 : A047206.P5264832210253127635.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(1 : ℤ), 3, 4, 6])
      (step := fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 2) (by simp)
    simp only [A047206.P5264832210253127635.a]
    simpa using h
  have hb3 : A047206.P5264832210253127635.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := [(1 : ℤ), 3, 4, 6])
      (step := fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := 3) (by simp)
    simp only [A047206.P5264832210253127635.a]
    simpa using h
  have hb_rec : ∀ m : ℕ, 4 ≤ m →
      A047206.P5264832210253127635.a m =
        A047206.P5264832210253127635.a (m - 1) +
          A047206.P5264832210253127635.a (m - 3) -
          A047206.P5264832210253127635.a (m - 4) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le (seeds := [(1 : ℤ), 3, 4, 6])
      (step := fun n aa => aa (n - 1) + aa (n - 3) - aa (n - 4)) (n := m) (by simpa using hm)
    simp only [A047206.P5264832210253127635.a]
    simpa [h1, h3, h4] using h
  have key : ∀ m : ℕ, (P844974595116436083.a m : ℤ) =
      A047206.P5264832210253127635.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [ha0, hb0]
        norm_num
      · rw [ha1, hb1]
        norm_num
      · rw [ha2, hb2]
        norm_num
      · rw [ha3, hb3]
        norm_num
    · have hm4 : 4 ≤ m := by omega
      have ih1 := ih (m - 1) (by omega)
      have ih3 := ih (m - 3) (by omega)
      have ih4 := ih (m - 4) (by omega)
      have hAn_nat : P844974595116436083.a m =
          P844974595116436083.a (m - 1) + P844974595116436083.f1 m := by
        have h := ha_succ (m - 1)
        rwa [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h
      have hA3_nat : P844974595116436083.a (m - 3) =
          P844974595116436083.a (m - 4) + P844974595116436083.f1 (m - 3) := by
        have h := ha_succ (m - 4)
        rwa [show m - 4 + 1 = m - 3 by omega] at h
      have hAn : (P844974595116436083.a m : ℤ) =
          (P844974595116436083.a (m - 1) : ℤ) + (P844974595116436083.f1 m : ℤ) := by
        exact_mod_cast hAn_nat
      have hA3 : (P844974595116436083.a (m - 3) : ℤ) =
          (P844974595116436083.a (m - 4) : ℤ) + (P844974595116436083.f1 (m - 3) : ℤ) := by
        exact_mod_cast hA3_nat
      have hfper_nat : P844974595116436083.f1 m =
          P844974595116436083.f1 (m - 3) := by
        have h := hperiod (m - 3) (by omega)
        rwa [show m - 3 + 3 = m by omega] at h
      have hfper : (P844974595116436083.f1 m : ℤ) =
          (P844974595116436083.f1 (m - 3) : ℤ) := by
        exact_mod_cast hfper_nat
      have hb := hb_rec m hm4
      linarith [hAn, hA3, ih1, ih3, ih4, hfper, hb]
  simp only [A047206, Nat.add_sub_cancel]
  exact key n

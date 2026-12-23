import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(lcm(2, n+3)/(n+3))²]+n` -/
theorem A047288.P5065921056186980311.correct : A047288.P5065921056186980311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ha_eq : ∀ m : ℕ, P5065921056186980311.a m =
        (∑ j ∈ Finset.range (m + 1), P5065921056186980311.f1 j) + (m : ℚ) := by
      intro m
      simp only [P5065921056186980311.a, SequenceMachineLib.memo_apply]
    have hb0 : P5430313875407042524.a 0 = 4 := by
      have h := SequenceMachineLib.rec_of_lt (α := ℤ) [4]
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := 0) (by simp)
      simpa [P5430313875407042524.a] using h
    have hb_int : ∀ m : ℕ, 1 ≤ m →
        P5430313875407042524.a m =
          7 * ((m : ℤ) + 1) - P5430313875407042524.a (m - 1) - 4 := by
      intro m hm
      have hlt : m - 1 < m := by omega
      have h := SequenceMachineLib.rec_of_le (α := ℤ) [4]
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := m) (by simpa using hm)
      simpa [P5430313875407042524.a, hlt] using h
    have hA : ∀ m : ℕ, (A047288 (m + 1) : ℚ) =
        (P5430313875407042524.a m : ℚ) := by
      intro m
      rfl
    have hf : ∀ j : ℕ, P5065921056186980311.f1 j =
        if Even j then 4 else 1 := by
      intro j
      by_cases hj : Even j
      · rw [if_pos hj]
        have hcop : Nat.Coprime 2 (j + 3) := by
          show Nat.gcd 2 (j + 3) = 1
          rw [Nat.gcd_rec]
          have hm : (j + 3) % 2 = 1 := by
            obtain ⟨t, ht⟩ := hj
            omega
          rw [hm, Nat.gcd_one_left]
        have hlcm : Nat.lcm 2 (j + 3) = 2 * (j + 3) := hcop.lcm_eq_mul
        simp only [P5065921056186980311.f1, SequenceMachineLib.memo_apply]
        rw [hlcm]
        push_cast
        have hx : ((j : ℚ) + 3) ≠ 0 := by positivity
        rw [mul_div_assoc, div_self hx, mul_one]
        norm_num
      · rw [if_neg hj]
        have hodd : Odd j := Nat.not_even_iff_odd.mp hj
        obtain ⟨t, ht⟩ := hodd
        have hdvd : (2 : ℕ) ∣ j + 3 := ⟨t + 2, by omega⟩
        have hlcm : Nat.lcm 2 (j + 3) = j + 3 :=
          Nat.dvd_antisymm (Nat.lcm_dvd hdvd dvd_rfl) (Nat.dvd_lcm_right 2 (j + 3))
        simp only [P5065921056186980311.f1, SequenceMachineLib.memo_apply]
        rw [hlcm]
        push_cast
        have hx : ((j : ℚ) + 3) ≠ 0 := by positivity
        rw [div_self hx]
        norm_num
    have hfpair : ∀ j : ℕ, P5065921056186980311.f1 j +
        P5065921056186980311.f1 (j + 1) = 5 := by
      intro j
      rw [hf j, hf (j + 1)]
      by_cases hj : Even j
      · rw [if_pos hj]
        have hne : ¬ Even (j + 1) := by
          obtain ⟨t, ht⟩ := hj
          rintro ⟨s, hs⟩
          omega
        rw [if_neg hne]
        norm_num
      · rw [if_neg hj]
        have hodd : Odd j := Nat.not_even_iff_odd.mp hj
        obtain ⟨t, ht⟩ := hodd
        have hev : Even (j + 1) := ⟨t + 1, by omega⟩
        rw [if_pos hev]
        norm_num
    have hf0 : P5065921056186980311.f1 0 = 4 := by simpa using hf 0
    have hf1v : P5065921056186980311.f1 1 = 1 := by
      show P5065921056186980311.f1 (0 + 1) = 1
      have h := hfpair 0
      rw [hf0] at h
      linarith
    by_cases hn0 : n = 0
    · subst hn0
      rw [ha_eq 0, hA 0, hb0]
      simp [Finset.sum_range_succ, hf0]
    · by_cases hn1 : n = 1
      · subst hn1
        have hb1 : P5430313875407042524.a 1 = 6 := by
          simpa [hb0] using hb_int 1 (by norm_num)
        rw [ha_eq 1, hA 1, hb1]
        norm_num [Finset.sum_range_succ, hf0, hf1v]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have ihk : P5065921056186980311.a k =
            (P5430313875407042524.a k : ℚ) := by
          have h := ih k (by omega)
          rwa [hA k] at h
        have hL : P5065921056186980311.a (k + 2) =
            P5065921056186980311.a k + 7 := by
          rw [ha_eq (k + 2), ha_eq k]
          have step1 : (∑ j ∈ Finset.range (k + 2 + 1),
              P5065921056186980311.f1 j) =
              (∑ j ∈ Finset.range (k + 2), P5065921056186980311.f1 j) +
                P5065921056186980311.f1 (k + 2) :=
            Finset.sum_range_succ _ _
          have step2 : (∑ j ∈ Finset.range (k + 2),
              P5065921056186980311.f1 j) =
              (∑ j ∈ Finset.range (k + 1), P5065921056186980311.f1 j) +
                P5065921056186980311.f1 (k + 1) :=
            Finset.sum_range_succ _ _
          rw [step1, step2]
          have hpair : P5065921056186980311.f1 (k + 1) +
              P5065921056186980311.f1 (k + 2) = 5 := hfpair (k + 1)
          push_cast
          linear_combination hpair
        have hb2 : P5430313875407042524.a (k + 2) =
            P5430313875407042524.a k + 7 := by
          have h1 := hb_int (k + 1) (by omega)
          have h2 := hb_int (k + 2) (by omega)
          have e1 : k + 1 - 1 = k := rfl
          have e2 : k + 2 - 1 = k + 1 := rfl
          rw [e1] at h1
          rw [e2] at h2
          push_cast at h1 h2
          linear_combination h2 - h1
        have hb2q : (P5430313875407042524.a (k + 2) : ℚ) =
            (P5430313875407042524.a k : ℚ) + 7 := by
          exact_mod_cast hb2
        rw [hA (k + 2), hL, hb2q, ihk]

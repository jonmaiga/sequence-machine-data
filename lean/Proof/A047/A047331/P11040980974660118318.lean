import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[val(or(4, n), 2)]+n` -/
theorem A047331.P11040980974660118318.correct : A047331.P11040980974660118318.Spec := by
  intro n
  have hv_zero : ∀ l : ℕ, ¬ 2 ∣ l → SequenceMachineLib.valuation l 2 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    rw [dif_neg]
    rintro ⟨_, _, h⟩
    exact hl h
  have hv_one : ∀ l : ℕ, 2 ∣ l → ¬ 2 ∣ (l / 2) →
      SequenceMachineLib.valuation l 2 = 1 := by
    intro l hdiv hnot
    have hpos : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h
        simp at hnot
      · exact h
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hpos, hdiv⟩, hv_zero _ hnot]
  have hv_two : ∀ l : ℕ, 2 ∣ l → 2 ∣ (l / 2) → ¬ 2 ∣ ((l / 2) / 2) →
      SequenceMachineLib.valuation l 2 = 2 := by
    intro l hdiv1 hdiv2 hnot
    have hpos : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h
        simp at hnot
      · exact h
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hpos, hdiv1⟩, hv_one _ hdiv2 hnot]
  have hb0 : ∀ m : ℕ, Nat.testBit (Nat.lor 4 m) 0 = Nat.testBit m 0 := by
    intro m
    simp [Nat.testBit_lor, show Nat.testBit 4 0 = false from by decide]
  have hb1 : ∀ m : ℕ, Nat.testBit (Nat.lor 4 m) 1 = Nat.testBit m 1 := by
    intro m
    simp [Nat.testBit_lor, show Nat.testBit 4 1 = false from by decide]
  have hb2 : ∀ m : ℕ, Nat.testBit (Nat.lor 4 m) 2 = true := by
    intro m
    simp [Nat.testBit_lor, show Nat.testBit 4 2 = true from by decide]
  have hval0 : ∀ m : ℕ, m % 2 = 1 →
      SequenceMachineLib.valuation (Nat.lor 4 m) 2 = 0 := by
    intro m hm
    apply hv_zero
    have hbm : Nat.testBit m 0 = true := by simp [Nat.testBit_zero, hm]
    have hblor : Nat.testBit (Nat.lor 4 m) 0 = true := by rw [hb0 m, hbm]
    have hmod1 : (Nat.lor 4 m) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hblor
    omega
  have hval1 : ∀ m : ℕ, m % 4 = 2 →
      SequenceMachineLib.valuation (Nat.lor 4 m) 2 = 1 := by
    intro m hm
    have hm2 : m % 2 = 0 := by omega
    have hmdiv : (m / 2) % 2 = 1 := by omega
    have hbm1 : Nat.testBit m 1 = true := by
      have h : Nat.testBit (m / 2) 0 = true := by
        simp [Nat.testBit_zero, hmdiv]
      simpa [Nat.testBit_succ] using h
    have hblor1 : Nat.testBit (Nat.lor 4 m) 1 = true := by rw [hb1 m, hbm1]
    have hbm0 : Nat.testBit m 0 = false := by simp [Nat.testBit_zero, hm2]
    have hblor0 : Nat.testBit (Nat.lor 4 m) 0 = false := by rw [hb0 m, hbm0]
    have hmodne : ¬ (Nat.lor 4 m) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hblor0
    have hmod0 : (Nat.lor 4 m) % 2 = 0 := by
      have hlt := Nat.mod_lt (Nat.lor 4 m) (show 0 < 2 by norm_num)
      omega
    have hbdiv : Nat.testBit ((Nat.lor 4 m) / 2) 0 = true := by
      simpa [Nat.testBit_succ] using hblor1
    have hmoddiv : ((Nat.lor 4 m) / 2) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hbdiv
    apply hv_one
    · omega
    · omega
  have hval2 : ∀ m : ℕ, m % 4 = 0 →
      SequenceMachineLib.valuation (Nat.lor 4 m) 2 = 2 := by
    intro m hm
    have hm2 : m % 2 = 0 := by omega
    have hmdiv : (m / 2) % 2 = 0 := by omega
    have hbm0 : Nat.testBit m 0 = false := by simp [Nat.testBit_zero, hm2]
    have hbm1 : Nat.testBit m 1 = false := by
      have h : Nat.testBit (m / 2) 0 = false := by
        simp [Nat.testBit_zero, hmdiv]
      simpa [Nat.testBit_succ] using h
    have hblor0 : Nat.testBit (Nat.lor 4 m) 0 = false := by rw [hb0 m, hbm0]
    have hblor1 : Nat.testBit (Nat.lor 4 m) 1 = false := by rw [hb1 m, hbm1]
    have hmodne : ¬ (Nat.lor 4 m) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hblor0
    have hmod0 : (Nat.lor 4 m) % 2 = 0 := by
      have hlt := Nat.mod_lt (Nat.lor 4 m) (show 0 < 2 by norm_num)
      omega
    have hbdiv0 : Nat.testBit ((Nat.lor 4 m) / 2) 0 = false := by
      simpa [Nat.testBit_succ] using hblor1
    have hmoddivne : ¬ ((Nat.lor 4 m) / 2) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hbdiv0
    have hmoddiv0 : ((Nat.lor 4 m) / 2) % 2 = 0 := by
      have hlt := Nat.mod_lt ((Nat.lor 4 m) / 2) (show 0 < 2 by norm_num)
      omega
    have hbdiv1 : Nat.testBit ((Nat.lor 4 m) / 2) 1 = true := by
      simpa [Nat.testBit_succ] using hb2 m
    have hbdivdiv : Nat.testBit (((Nat.lor 4 m) / 2) / 2) 0 = true := by
      simpa [Nat.testBit_succ] using hbdiv1
    have hmoddivdiv : (((Nat.lor 4 m) / 2) / 2) % 2 = 1 := by
      simpa [Nat.testBit_zero] using hbdivdiv
    apply hv_two
    · omega
    · omega
    · omega
  have hf : ∀ j : ℕ, P11040980974660118318.f1 j =
      SequenceMachineLib.valuation (Nat.lor 4 j) 2 := by
    intro j
    simp [P11040980974660118318.f1]
  have hper : ∀ m : ℕ, P11040980974660118318.f1 (m + 4) =
      P11040980974660118318.f1 m := by
    intro m
    rw [hf (m + 4), hf m]
    have hm4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
      have hlt := Nat.mod_lt m (show 0 < 4 by norm_num)
      omega
    rcases hm4 with h | h | h | h
    · rw [hval2 _ (by omega), hval2 _ h]
    · rw [hval0 _ (by omega), hval0 _ (by omega)]
    · rw [hval1 _ (by omega), hval1 _ h]
    · rw [hval0 _ (by omega), hval0 _ (by omega)]
  have ha_def : ∀ k : ℕ, P11040980974660118318.a k =
      (∑ j ∈ Finset.range (k + 1), P11040980974660118318.f1 j) + k := by
    intro k
    simp [P11040980974660118318.a]
  have hf0 : P11040980974660118318.f1 0 = 2 := by
    rw [hf 0]
    exact hval2 0 (by decide)
  have hf1 : P11040980974660118318.f1 1 = 0 := by
    rw [hf 1]
    exact hval0 1 (by decide)
  have hf2 : P11040980974660118318.f1 2 = 1 := by
    rw [hf 2]
    exact hval1 2 (by decide)
  have hf3 : P11040980974660118318.f1 3 = 0 := by
    rw [hf 3]
    exact hval0 3 (by decide)
  have hf4 : P11040980974660118318.f1 4 = 2 := by
    rw [hf 4]
    exact hval2 4 (by decide)
  have hR0 : P11004458046640556631.a 0 = 2 := by
    show SequenceMachineLib.rec [2, 3, 5, 6, 9]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 2
    exact SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
  have hR1 : P11004458046640556631.a 1 = 3 := by
    show SequenceMachineLib.rec [2, 3, 5, 6, 9]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 3
    exact SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
  have hR2 : P11004458046640556631.a 2 = 5 := by
    show SequenceMachineLib.rec [2, 3, 5, 6, 9]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 5
    exact SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
  have hR3 : P11004458046640556631.a 3 = 6 := by
    show SequenceMachineLib.rec [2, 3, 5, 6, 9]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 6
    exact SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
  have hR4 : P11004458046640556631.a 4 = 9 := by
    show SequenceMachineLib.rec [2, 3, 5, 6, 9]
      (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 9
    exact SequenceMachineLib.rec_of_lt _ _
      (show (4 : ℕ) < ([2, 3, 5, 6, 9] : List ℤ).length by decide)
  have key : ∀ n : ℕ, (P11040980974660118318.a n : ℤ) =
      P11004458046640556631.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          simp [ha_def, hf0, hf1, hf2, hf3, hf4, hR0, hR1, hR2, hR3, hR4,
            Finset.sum_range_succ] <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hper5 : P11040980974660118318.f1 (m + 5) =
            P11040980974660118318.f1 (m + 1) := hper (m + 1)
        have hs5 : (∑ j ∈ Finset.range (m + 6), P11040980974660118318.f1 j) =
            (∑ j ∈ Finset.range (m + 5), P11040980974660118318.f1 j) +
            P11040980974660118318.f1 (m + 5) := Finset.sum_range_succ _ _
        have hs1 : (∑ j ∈ Finset.range (m + 2), P11040980974660118318.f1 j) =
            (∑ j ∈ Finset.range (m + 1), P11040980974660118318.f1 j) +
            P11040980974660118318.f1 (m + 1) := Finset.sum_range_succ _ _
        have e1 : P11040980974660118318.a (m + 5) +
            P11040980974660118318.a m =
            P11040980974660118318.a (m + 4) +
            P11040980974660118318.a (m + 1) := by
          rw [ha_def (m + 5), ha_def (m + 4), ha_def (m + 1), ha_def m]
          show ((∑ j ∈ Finset.range (m + 6), P11040980974660118318.f1 j) + (m + 5)) +
              ((∑ j ∈ Finset.range (m + 1), P11040980974660118318.f1 j) + m) =
            ((∑ j ∈ Finset.range (m + 5), P11040980974660118318.f1 j) + (m + 4)) +
              ((∑ j ∈ Finset.range (m + 2), P11040980974660118318.f1 j) + (m + 1))
          rw [hs5, hs1]
          omega
        have eZ : (P11040980974660118318.a (m + 5) : ℤ) =
            (P11040980974660118318.a (m + 4) : ℤ) +
            (P11040980974660118318.a (m + 1) : ℤ) -
            (P11040980974660118318.a m : ℤ) := by
          have hcast : ((P11040980974660118318.a (m + 5) +
              P11040980974660118318.a m : ℕ) : ℤ) =
              ((P11040980974660118318.a (m + 4) +
              P11040980974660118318.a (m + 1) : ℕ) : ℤ) := by
            exact_mod_cast e1
          rw [Nat.cast_add, Nat.cast_add] at hcast
          linarith
        have hlen : ([2, 3, 5, 6, 9] : List ℤ).length ≤ m + 5 := by
          have hlen5 : ([2, 3, 5, 6, 9] : List ℤ).length = 5 := rfl
          omega
        have hrec_step := SequenceMachineLib.rec_of_le
          ([2, 3, 5, 6, 9] : List ℤ)
          (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) hlen
        have hrec : P11004458046640556631.a (m + 5) =
            P11004458046640556631.a (m + 4) +
            P11004458046640556631.a (m + 1) -
            P11004458046640556631.a m := by
          show SequenceMachineLib.rec [2, 3, 5, 6, 9]
              (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) (m + 5) =
            SequenceMachineLib.rec [2, 3, 5, 6, 9]
              (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) (m + 4) +
            SequenceMachineLib.rec [2, 3, 5, 6, 9]
              (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) (m + 1) -
            SequenceMachineLib.rec [2, 3, 5, 6, 9]
              (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) m
          rw [hrec_step]
          simp only []
          rw [show m + 5 - 1 = m + 4 by omega,
            show m + 5 - 4 = m + 1 by omega,
            show m + 5 - 5 = m by omega,
            if_pos (show m + 4 < m + 5 by omega),
            if_pos (show m + 1 < m + 5 by omega),
            if_pos (show m < m + 5 by omega)]
        rw [eZ, ih (m + 4) (by omega), ih (m + 1) (by omega),
          ih m (by omega), hrec]
  rw [show A047331 (n + 1) = P11004458046640556631.a n from by
    simp [A047331]]
  exact key n

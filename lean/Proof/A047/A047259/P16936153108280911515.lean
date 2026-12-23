import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(3, n)/6]` -/
theorem A047259.P16936153108280911515.correct : A047259.P16936153108280911515.Spec := by
  intro n
  have hlcm_dvd : ∀ j : ℕ, 3 ∣ j → Nat.lcm 3 j = j := by
    intro j hj
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd hj (dvd_refl j)
    · exact Nat.dvd_lcm_right 3 j
  have hlcm_not : ∀ j : ℕ, ¬ 3 ∣ j → Nat.lcm 3 j = 3 * j := by
    intro j hjnot
    have hgcd : Nat.gcd 3 j = 1 := by
      have hpos : 0 < Nat.gcd 3 j := by
        apply Nat.gcd_pos_of_pos_left
        norm_num
      have hdvd3 : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
      have hdvdj : Nat.gcd 3 j ∣ j := Nat.gcd_dvd_right 3 j
      have hle : Nat.gcd 3 j ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
      have hcase : Nat.gcd 3 j = 1 ∨ Nat.gcd 3 j = 2 ∨ Nat.gcd 3 j = 3 := by omega
      rcases hcase with h | h | h
      · exact h
      · obtain ⟨a, ha⟩ := hdvd3
        rw [h] at ha
        omega
      · exfalso
        apply hjnot
        rw [← h]
        exact hdvdj
    have hmul := Nat.gcd_mul_lcm 3 j
    rw [hgcd] at hmul
    simpa using hmul
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < P16936153108280911515.f1 j) ↔ 6 * n < Nat.lcm 3 j := by
    intro j
    show (n : ℚ) < (Nat.lcm 3 j : ℚ) / 6 ↔ 6 * n < Nat.lcm 3 j
    constructor
    · intro h
      have h6 : ((6 * n : ℕ) : ℚ) < ((Nat.lcm 3 j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h6
    · intro h
      have h6 : ((6 * n : ℕ) : ℚ) < ((Nat.lcm 3 j : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h6
      linarith
  have key : ∀ c : ℕ, 6 * n < Nat.lcm 3 c → (∀ j : ℕ, j < c → Nat.lcm 3 j ≤ 6 * n) →
      P16936153108280911515.a n = c := by
    intro c hcpos hcbound
    have hp0 : (n : ℚ) < P16936153108280911515.f1 c := (hp_iff c).mpr hcpos
    have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P16936153108280911515.f1 j) c = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P16936153108280911515.f1 j)
          (Finset.range c) = ∅ := by
        ext j
        constructor
        · intro hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjlt, hjp⟩ := hj
          have h1 := (hp_iff j).mp hjp
          have h2 := hcbound j hjlt
          omega
        · intro hj
          simp at hj
      rw [hf]
      simp
    have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < P16936153108280911515.f1 j) 0 = c := by
      have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P16936153108280911515.f1 j) hp0
      rwa [hcount] at h
    show SequenceMachineLib.nth (fun j : ℕ => (n : ℚ) < P16936153108280911515.f1 j) 0 = c
    rw [SequenceMachineLib.nth_eq, hnth]
  have hb0 : A047259.P9768234234403488961.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) 0 = 1
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 0) (by norm_num)
    simpa using h
  have hb1 : A047259.P9768234234403488961.a 1 = 4 := by
    show SequenceMachineLib.rec ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) 1 = 4
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 1) (by norm_num)
    simpa using h
  have hb2 : A047259.P9768234234403488961.a 2 = 5 := by
    show SequenceMachineLib.rec ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) 2 = 5
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := 2) (by norm_num)
    simpa using h
  have hb_step : ∀ m : ℕ, 3 ≤ m →
      A047259.P9768234234403488961.a m = A047259.P9768234234403488961.a (m - 3) + 6 := by
    intro m hm
    show SequenceMachineLib.rec ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) m =
      SequenceMachineLib.rec ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (m - 3) + 6
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ)
      (fun n a => a (n - 3) + 6) (n := m) (by simpa using hm)
    have hlt : m - 3 < m := by omega
    simpa [hlt] using h
  have hB_0 : ∀ k : ℕ, A047259.P9768234234403488961.a (3 * k) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simpa using hb0
    | succ k ih =>
      have hstep := hb_step (3 * (k + 1)) (by omega)
      rw [show 3 * (k + 1) - 3 = 3 * k by omega, ih] at hstep
      omega
  have hB_1 : ∀ k : ℕ, A047259.P9768234234403488961.a (3 * k + 1) = 6 * k + 4 := by
    intro k
    induction k with
    | zero => simpa using hb1
    | succ k ih =>
      have hstep := hb_step (3 * (k + 1) + 1) (by omega)
      rw [show 3 * (k + 1) + 1 - 3 = 3 * k + 1 by omega, ih] at hstep
      omega
  have hB_2 : ∀ k : ℕ, A047259.P9768234234403488961.a (3 * k + 2) = 6 * k + 5 := by
    intro k
    induction k with
    | zero => simpa using hb2
    | succ k ih =>
      have hstep := hb_step (3 * (k + 1) + 2) (by omega)
      rw [show 3 * (k + 1) + 2 - 3 = 3 * k + 2 by omega, ih] at hstep
      omega
  obtain ⟨k, hk | hk | hk⟩ : ∃ k : ℕ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩
  · subst hk
    have ha : P16936153108280911515.a (3 * k) = 6 * k + 1 := by
      apply key
      · have hndvd : ¬ 3 ∣ (6 * k + 1) := by
          rintro ⟨t, ht⟩
          omega
        rw [hlcm_not _ hndvd]
        omega
      · intro j hj
        by_cases h3 : 3 ∣ j
        · rw [hlcm_dvd j h3]
          omega
        · rw [hlcm_not j h3]
          omega
    show ((P16936153108280911515.a (3 * k) : ℕ) : ℤ) =
      ((A047259.P9768234234403488961.a (3 * k) : ℕ) : ℤ)
    rw [ha, hB_0 k]
  · subst hk
    have ha : P16936153108280911515.a (3 * k + 1) = 6 * k + 4 := by
      apply key
      · have hndvd : ¬ 3 ∣ (6 * k + 4) := by
          rintro ⟨t, ht⟩
          omega
        rw [hlcm_not _ hndvd]
        omega
      · intro j hj
        by_cases h3 : 3 ∣ j
        · rw [hlcm_dvd j h3]
          omega
        · rw [hlcm_not j h3]
          by_cases hjeq : j = 6 * k + 3
          · exfalso
            apply h3
            exact ⟨2 * k + 1, by omega⟩
          · omega
    show ((P16936153108280911515.a (3 * k + 1) : ℕ) : ℤ) =
      ((A047259.P9768234234403488961.a (3 * k + 1) : ℕ) : ℤ)
    rw [ha, hB_1 k]
  · subst hk
    have ha : P16936153108280911515.a (3 * k + 2) = 6 * k + 5 := by
      apply key
      · have hndvd : ¬ 3 ∣ (6 * k + 5) := by
          rintro ⟨t, ht⟩
          omega
        rw [hlcm_not _ hndvd]
        omega
      · intro j hj
        by_cases h3 : 3 ∣ j
        · rw [hlcm_dvd j h3]
          omega
        · rw [hlcm_not j h3]
          omega
    show ((P16936153108280911515.a (3 * k + 2) : ℕ) : ℤ) =
      ((A047259.P9768234234403488961.a (3 * k + 2) : ℕ) : ℤ)
    rw [ha, hB_2 k]

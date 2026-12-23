import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(gcd(3, n)+2*n)/4]` -/
theorem A047244.P17880585984052702395.correct : A047244.P17880585984052702395.Spec := by
  intro n
  have hgcd_cases : ∀ j : ℕ, Nat.gcd 3 j = 1 ∨ Nat.gcd 3 j = 3 := by
    intro j
    have hdvd : Nat.gcd 3 j ∣ 3 := Nat.gcd_dvd_left 3 j
    have hpos : 0 < Nat.gcd 3 j := Nat.gcd_pos_of_pos_left j (by norm_num)
    have hle : Nat.gcd 3 j ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have hne2 : Nat.gcd 3 j ≠ 2 := by
      intro h
      rw [h] at hdvd
      exact (by decide : ¬ ((2 : ℕ) ∣ 3)) hdvd
    omega
  have hgcd_three : ∀ j : ℕ, Nat.gcd 3 j = 3 ↔ 3 ∣ j := by
    intro j
    constructor
    · intro h
      rw [← h]
      exact Nat.gcd_dvd_right 3 j
    · intro h
      rcases hgcd_cases j with h1 | h3
      · have hdvd : 3 ∣ Nat.gcd 3 j := Nat.dvd_gcd dvd_rfl h
        rw [h1] at hdvd
        exact absurd hdvd (by decide)
      · exact h3
  have hgcd_le : ∀ j : ℕ, Nat.gcd 3 j ≤ 3 := by
    intro j
    rcases hgcd_cases j with h | h <;> omega
  have hgcd_ge_one : ∀ j : ℕ, 1 ≤ Nat.gcd 3 j := by
    intro j
    rcases hgcd_cases j with h | h <;> omega
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < P17880585984052702395.f1 j) ↔
      4 * n < Nat.gcd 3 j + 2 * j := by
    intro j
    have hf : P17880585984052702395.f1 j =
        ((Nat.gcd 3 j : ℚ) + 2 * (j : ℚ)) / 4 := by
      unfold P17880585984052702395.f1
      simp
    rw [hf]
    constructor
    · intro h
      have h2 : (4 : ℚ) * (n : ℚ) < (Nat.gcd 3 j : ℚ) + 2 * (j : ℚ) := by
        linarith
      exact_mod_cast h2
    · intro h
      have h2 : (4 : ℚ) * (n : ℚ) < (Nat.gcd 3 j : ℚ) + 2 * (j : ℚ) := by
        exact_mod_cast h
      linarith
  have ha_eq : P17880585984052702395.a n =
      if n % 3 = 2 then 2 * n - 1 else 2 * n := by
    have hinf : {j : ℕ | (n : ℚ) < P17880585984052702395.f1 j}.Infinite := by
      first
        | apply Set.infinite_of_forall_exists_gt
        | apply Set.Infinite.of_forall_exists_gt
        | apply Nat.infinite_of_forall_exists_gt
      intro a
      refine ⟨a + 2 * n + 1, ?_, by omega⟩
      show (n : ℚ) < P17880585984052702395.f1 (a + 2 * n + 1)
      rw [hp_iff]
      have hg := hgcd_ge_one (a + 2 * n + 1)
      omega
    show SequenceMachineLib.nth
        (fun j : ℕ => (n : ℚ) < P17880585984052702395.f1 j) 0 = _
    rw [SequenceMachineLib.nth_eq]
    by_cases hn2 : n % 3 = 2
    · rw [if_pos hn2]
      have hdvd : 3 ∣ 2 * n - 1 := by omega
      have hgcd_eq : Nat.gcd 3 (2 * n - 1) = 3 := (hgcd_three _).mpr hdvd
      have hp : (n : ℚ) < P17880585984052702395.f1 (2 * n - 1) := by
        rw [hp_iff, hgcd_eq]
        omega
      have hnot : ∀ j : ℕ, j < 2 * n - 1 →
          ¬ ((n : ℚ) < P17880585984052702395.f1 j) := by
        intro j hj hjp
        have hlt := (hp_iff j).mp hjp
        have hle := hgcd_le j
        omega
      have hcount : Nat.count
          (fun j : ℕ => (n : ℚ) < P17880585984052702395.f1 j) (2 * n - 1) = 0 := by
        rw [Nat.count_eq_card_filter_range]
        have hempty : Finset.filter
            (fun j : ℕ => (n : ℚ) < P17880585984052702395.f1 j)
            (Finset.range (2 * n - 1)) = ∅ := by
          ext m
          constructor
          · intro hm
            rw [Finset.mem_filter] at hm
            obtain ⟨hm1, hm2⟩ := hm
            rw [Finset.mem_range] at hm1
            exact absurd hm2 (hnot m hm1)
          · intro hm
            simp at hm
        rw [hempty]
        simp
      first
        | exact (Nat.nth_eq_iff hinf).mpr ⟨hp, hcount⟩
        | exact hcount ▸ Nat.nth_count hp hinf
        | exact (Nat.nth_eq_iff).mpr ⟨hp, hcount⟩
        | exact hcount ▸ Nat.nth_count hp
    · rw [if_neg hn2]
      have hp : (n : ℚ) < P17880585984052702395.f1 (2 * n) := by
        rw [hp_iff]
        have hg := hgcd_ge_one (2 * n)
        omega
      have hnot : ∀ j : ℕ, j < 2 * n →
          ¬ ((n : ℚ) < P17880585984052702395.f1 j) := by
        intro j hj hjp
        have hlt := (hp_iff j).mp hjp
        rcases hgcd_cases j with hg | hg
        · omega
        · have hdvdj : 3 ∣ j := (hgcd_three j).mp hg
          have hdvd2 : 3 ∣ 2 * n - 1 := by omega
          omega
      have hcount : Nat.count
          (fun j : ℕ => (n : ℚ) < P17880585984052702395.f1 j) (2 * n) = 0 := by
        rw [Nat.count_eq_card_filter_range]
        have hempty : Finset.filter
            (fun j : ℕ => (n : ℚ) < P17880585984052702395.f1 j)
            (Finset.range (2 * n)) = ∅ := by
          ext m
          constructor
          · intro hm
            rw [Finset.mem_filter] at hm
            obtain ⟨hm1, hm2⟩ := hm
            rw [Finset.mem_range] at hm1
            exact absurd hm2 (hnot m hm1)
          · intro hm
            simp at hm
        rw [hempty]
        simp
      first
        | exact (Nat.nth_eq_iff hinf).mpr ⟨hp, hcount⟩
        | exact hcount ▸ Nat.nth_count hp hinf
        | exact (Nat.nth_eq_iff).mpr ⟨hp, hcount⟩
        | exact hcount ▸ Nat.nth_count hp
  have hr0 : P6841592920032044211.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 0
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr1 : P6841592920032044211.a 1 = 2 := by
    show SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr2 : P6841592920032044211.a 2 = 3 := by
    show SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 3
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hr3 : P6841592920032044211.a 3 = 6 := by
    show SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 6
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hstep : ∀ m : ℕ, 4 ≤ m → P6841592920032044211.a m =
      P6841592920032044211.a (m - 1) + P6841592920032044211.a (m - 3) -
        P6841592920032044211.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    show SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m =
      SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 1) +
        SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 3) -
        SequenceMachineLib.rec ([0, 2, 3, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (m - 4)
    simpa [show m - 1 < m by omega, show m - 3 < m by omega,
      show m - 4 < m by omega] using h
  have hrec : ∀ m : ℕ, P6841592920032044211.a m =
      if m % 3 = 2 then 2 * (m : ℤ) - 1 else 2 * (m : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> norm_num [hr0, hr1, hr2, hr3]
    · have hm4' : 4 ≤ m := by omega
      have hc1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
        rw [Nat.cast_sub (show (1 : ℕ) ≤ m by omega)]
        norm_num
      have hc3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by
        rw [Nat.cast_sub (show (3 : ℕ) ≤ m by omega)]
        norm_num
      have hc4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by
        rw [Nat.cast_sub (show (4 : ℕ) ≤ m by omega)]
        norm_num
      rw [hstep m hm4', ih (m - 1) (by omega), ih (m - 3) (by omega),
        ih (m - 4) (by omega)]
      have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · rw [if_neg (show ¬ m % 3 = 2 by omega),
          if_pos (show (m - 1) % 3 = 2 by omega),
          if_neg (show ¬ (m - 3) % 3 = 2 by omega),
          if_pos (show (m - 4) % 3 = 2 by omega), hc1, hc3, hc4]
        ring
      · rw [if_neg (show ¬ m % 3 = 2 by omega),
          if_neg (show ¬ (m - 1) % 3 = 2 by omega),
          if_neg (show ¬ (m - 3) % 3 = 2 by omega),
          if_neg (show ¬ (m - 4) % 3 = 2 by omega), hc1, hc3, hc4]
        ring
      · rw [if_neg (show ¬ (m - 1) % 3 = 2 by omega),
          if_pos (show (m - 3) % 3 = 2 by omega),
          if_neg (show ¬ (m - 4) % 3 = 2 by omega),
          if_pos (show m % 3 = 2 by omega), hc1, hc3, hc4]
        ring
  have hA : A047244 (n + 1) = P6841592920032044211.a n := rfl
  rw [hA, ha_eq, hrec n]
  by_cases hn2 : n % 3 = 2
  · rw [if_pos hn2, if_pos hn2]
    simp [Nat.cast_sub (show (1 : ℕ) ≤ 2 * n by omega)]
  · rw [if_neg hn2, if_neg hn2]
    simp

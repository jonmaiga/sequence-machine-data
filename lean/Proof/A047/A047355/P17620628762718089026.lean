import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{d}[n, round(3/#²)]]` -/
theorem A047355.P17620628762718089026.correct : A047355.P17620628762718089026.Spec := by
  intro n
  have hterm : ∀ d : ℕ, SequenceMachineLib.roundAway (3 / (d ^ 2 : ℚ)) =
      (if d = 1 then (3 : ℤ) else 0) + (if d = 2 then (1 : ℤ) else 0) := by
    intro d
    unfold SequenceMachineLib.roundAway
    have hnn : (0 : ℚ) ≤ 3 / (d : ℚ) ^ 2 :=
      div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg d) 2)
    rw [if_pos hnn]
    by_cases h1 : d = 1
    · subst h1
      norm_num
    by_cases h2 : d = 2
    · subst h2
      norm_num
    by_cases h0 : d = 0
    · subst h0
      norm_num
    have hd3 : 3 ≤ d := by omega
    have hdposR : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
    have hdpos : (0 : ℚ) < (d : ℚ) ^ 2 := pow_pos hdposR 2
    have hlt : (3 : ℚ) / (d : ℚ) ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ hdpos]
      have hsqn : 3 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd3 2
      have hsq : (9 : ℚ) ≤ (d : ℚ) ^ 2 := by exact_mod_cast hsqn
      nlinarith
    have hfloor : ⌊3 / (d : ℚ) ^ 2 + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · push_cast
        linarith [hnn]
      · push_cast
        linarith [hlt]
    rw [hfloor]
    simp [h1, h2]
  have hf1 : ∀ m : ℕ, P17620628762718089026.f1 m =
      if m = 0 then 0 else 3 + (if 2 ∣ m then (1 : ℤ) else 0) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [P17620628762718089026.f1, P17620628762718089026.f2]
    have hsum : P17620628762718089026.f1 m =
        ∑ d ∈ Nat.divisors m, SequenceMachineLib.roundAway (3 / (d ^ 2 : ℚ)) := by
      simp only [P17620628762718089026.f1, P17620628762718089026.f2,
        SequenceMachineLib.memo_apply]
    rw [hsum]
    have hrewrite : (∑ d ∈ Nat.divisors m,
        SequenceMachineLib.roundAway (3 / (d ^ 2 : ℚ))) =
        ∑ d ∈ Nat.divisors m,
          ((if d = 1 then (3 : ℤ) else 0) + (if d = 2 then (1 : ℤ) else 0)) :=
      Finset.sum_congr rfl fun d _ => hterm d
    rw [hrewrite, Finset.sum_add_distrib]
    have h1mem : (1 : ℕ) ∈ Nat.divisors m :=
      Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
    have hsum1 : (∑ d ∈ Nat.divisors m, if d = 1 then (3 : ℤ) else 0) = 3 := by
      rw [Finset.sum_ite_eq']
      simp [h1mem]
    have hsum2 : (∑ d ∈ Nat.divisors m, if d = 2 then (1 : ℤ) else 0) =
        if 2 ∣ m then (1 : ℤ) else 0 := by
      rw [Finset.sum_ite_eq']
      by_cases hdvd : 2 ∣ m
      · have hmem : (2 : ℕ) ∈ Nat.divisors m :=
          Nat.mem_divisors.mpr ⟨hdvd, hm⟩
        simp [hmem, hdvd]
      · have hmem : (2 : ℕ) ∉ Nat.divisors m :=
          fun h => hdvd (Nat.mem_divisors.mp h).1
        simp [hmem, hdvd]
    rw [hsum1, hsum2, if_neg hm]
  have hf1pair : ∀ k : ℕ, P17620628762718089026.f1 (k + 1) +
      P17620628762718089026.f1 (k + 2) = 7 := by
    intro k
    rw [hf1 (k + 1), hf1 (k + 2)]
    have hne1 : k + 1 ≠ 0 := by omega
    have hne2 : k + 2 ≠ 0 := by omega
    rw [if_neg hne1, if_neg hne2]
    by_cases hd : 2 ∣ k + 1
    · have hd2 : ¬ 2 ∣ k + 2 := by omega
      rw [if_pos hd, if_neg hd2]
      norm_num
    · have hd2 : 2 ∣ k + 2 := by omega
      rw [if_neg hd, if_pos hd2]
      norm_num
  have ha_def : ∀ m : ℕ, P17620628762718089026.a m =
      ∑ j ∈ Finset.range (m + 1), P17620628762718089026.f1 j := by
    intro m
    simp only [P17620628762718089026.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ m : ℕ, P17620628762718089026.a (m + 1) =
      P17620628762718089026.a m + P17620628762718089026.f1 (m + 1) := by
    intro m
    rw [ha_def (m + 1), ha_def m, Finset.sum_range_succ]
  have ha0 : P17620628762718089026.a 0 = 0 := by
    rw [ha_def 0]
    simp [hf1 0]
  have ha1 : P17620628762718089026.a 1 = 3 := by
    have hf11 : P17620628762718089026.f1 1 = 3 := by
      rw [hf1 1]
      norm_num
    simpa [ha0, hf11] using ha_succ 0
  have ha_add2 : ∀ m : ℕ, P17620628762718089026.a (m + 2) =
      P17620628762718089026.a m + 7 := by
    intro m
    calc P17620628762718089026.a (m + 2) =
        P17620628762718089026.a (m + 1) + P17620628762718089026.f1 (m + 2) :=
        ha_succ (m + 1)
      _ = (P17620628762718089026.a m + P17620628762718089026.f1 (m + 1)) +
          P17620628762718089026.f1 (m + 2) := by rw [ha_succ m]
      _ = P17620628762718089026.a m + 7 := by
        have hpair := hf1pair m
        linarith [hpair]
  have hB0 : A047355.P9536349142779926897.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) 0 = 0
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3] : List ℕ)
      (fun n a => a (n - 2) + 7) 0 (by decide)
    simpa using h
  have hB1 : A047355.P9536349142779926897.a 1 = 3 := by
    show SequenceMachineLib.rec ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) 1 = 3
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3] : List ℕ)
      (fun n a => a (n - 2) + 7) 1 (by decide)
    simpa using h
  have hBadd : ∀ m : ℕ, A047355.P9536349142779926897.a (m + 2) =
      A047355.P9536349142779926897.a m + 7 := by
    intro m
    show SequenceMachineLib.rec ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) (m + 2) =
      SequenceMachineLib.rec ([0, 3] : List ℕ) (fun n a => a (n - 2) + 7) m + 7
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([0, 3] : List ℕ)
      (fun n a => a (n - 2) + 7) (m + 2) (Nat.le_add_left 2 m)
    rw [h]
    have hlt : m < m + 2 := by omega
    simp [hlt]
  have key : ∀ m : ℕ, P17620628762718089026.a m =
      ((A047355.P9536349142779926897.a m : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm0 : m = 0
    · subst hm0
      simp [ha0, hB0]
    by_cases hm1 : m = 1
    · subst hm1
      simp [ha1, hB1]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    simp [ha_add2 k, hBadd k, IH k (show k < k + 2 by omega)]
  rw [key n]
  simp [A047355]

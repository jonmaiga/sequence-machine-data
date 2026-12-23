import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047311(n+1), A008589(n)]` -/
theorem A047312.P13289201622885742958.correct : A047312.P13289201622885742958.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047312.P13289201622885742958.f1 j =
      A047311.P14346593823484831739.a j := by
    intro j
    simp [A047312.P13289201622885742958.f1, A047311]
  have hf2 : ∀ j : ℕ, A047312.P13289201622885742958.f2 j = 7 * (j : ℤ) := by
    intro j
    simp only [A047312.P13289201622885742958.f2, A008589,
      A008589.P8963889148823201939.a, SequenceMachineLib.memo_apply,
      Nat.cast_mul, Nat.cast_ofNat]
  have hBstep : ∀ n : ℕ, 4 ≤ n →
      A047311.P14346593823484831739.a n =
      A047311.P14346593823484831739.a (n - 1) +
      A047311.P14346593823484831739.a (n - 3) -
      A047311.P14346593823484831739.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp; omega)
    simp only [A047311.P14346593823484831739.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hB0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hBf : ∀ n : ℕ, A047311.P14346593823484831739.a n =
      7 * ((n / 3 : ℕ) : ℤ) + 4 + ((n % 3 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> simp [hB0, hB1, hB2, hB3]
    · have e1 := ih (n - 1) (by omega)
      have e2 := ih (n - 3) (by omega)
      have e3 := ih (n - 4) (by omega)
      rw [hBstep n (by omega), e1, e2, e3]
      omega
  have hCstep : ∀ n : ℕ, 5 ≤ n →
      A047312.P2553062006577992457.a n =
      A047312.P2553062006577992457.a (n - 1) +
      A047312.P2553062006577992457.a (n - 4) -
      A047312.P2553062006577992457.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (by simp; omega)
    simp only [A047312.P2553062006577992457.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
  have hC0 : A047312.P2553062006577992457.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hC1 : A047312.P2553062006577992457.a 1 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hC2 : A047312.P2553062006577992457.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hC3 : A047312.P2553062006577992457.a 3 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hC4 : A047312.P2553062006577992457.a 4 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047312.P2553062006577992457.a] using h
  have hCf : ∀ n : ℕ, A047312.P2553062006577992457.a n =
      7 * ((n / 4 : ℕ) : ℤ) +
      (if n % 4 = 0 then (0 : ℤ) else if n % 4 = 1 then 4 else if n % 4 = 2 then 5 else 6) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 5
    · interval_cases n <;> simp [hC0, hC1, hC2, hC3, hC4]
    · rw [hCstep n (by omega), ih (n - 1) (by omega), ih (n - 4) (by omega),
        ih (n - 5) (by omega)]
      omega
  have hp_iff : ∀ x : ℕ,
      ((∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1, hBf] at hj
        omega
      · rw [hf2] at hj
        omega
    · intro h
      by_cases h0 : x % 7 = 0
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        omega
      · left
        refine ⟨3 * (x / 7) + (x % 7 - 4), ?_⟩
        rw [hf1, hBf]
        omega
  have hcount_f : ∀ y : ℕ,
      Nat.count (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) y =
      4 * (y / 7) + (if y % 7 = 0 then 0 else if y % 7 ≤ 4 then 1 else
        if y % 7 = 5 then 2 else 3) := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
        rw [Nat.count_succ, ih]
        by_cases hp : ((∃ j, A047312.P13289201622885742958.f1 j = (y : ℤ)) ∨
            ∃ j, A047312.P13289201622885742958.f2 j = (y : ℤ))
        · rw [if_pos hp]
          have hmod := (hp_iff y).mp hp
          split_ifs <;> omega
        · rw [if_neg hp]
          have hmod : ¬ (y % 7 = 0 ∨ y % 7 = 4 ∨ y % 7 = 5 ∨ y % 7 = 6) :=
            fun hh => hp ((hp_iff y).mpr hh)
          split_ifs <;> omega
  have ha : A047312.P13289201622885742958.a n =
      Nat.nth (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) n := by
    simp only [A047312.P13289201622885742958.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  rw [ha]
  have htarget : A047312 (n + 1) = A047312.P2553062006577992457.a n := by
    simp [A047312]
  rw [htarget, hCf n]
  obtain ⟨q, s, hs, hn_eq⟩ : ∃ q s, s < 4 ∧ n = 4 * q + s :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hq_div : n / 4 = q := by omega
  have hs_mod : n % 4 = s := by omega
  rw [hq_div, hs_mod]
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl
  · have hymod : (7 * q) % 7 = 0 := by omega
    have hydiv : (7 * q) / 7 = q := by omega
    have hp_y : (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q) :=
      (hp_iff _).mpr (by omega)
    have hcount_y : Nat.count (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q) = n := by
      rw [hcount_f, hymod, hydiv]
      simp
      omega
    have hnth_y : Nat.nth (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) n = 7 * q := by
      have h := Nat.nth_count (p := fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) hp_y
      rw [hcount_y] at h
      exact h
    rw [hnth_y]
    simp
  · have hymod : (7 * q + 4) % 7 = 4 := by omega
    have hydiv : (7 * q + 4) / 7 = q := by omega
    have hp_y : (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 4) :=
      (hp_iff _).mpr (by omega)
    have hcount_y : Nat.count (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 4) = n := by
      rw [hcount_f, hymod, hydiv]
      simp
      omega
    have hnth_y : Nat.nth (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) n = 7 * q + 4 := by
      have h := Nat.nth_count (p := fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) hp_y
      rw [hcount_y] at h
      exact h
    rw [hnth_y]
    simp
  · have hymod : (7 * q + 5) % 7 = 5 := by omega
    have hydiv : (7 * q + 5) / 7 = q := by omega
    have hp_y : (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 5) :=
      (hp_iff _).mpr (by omega)
    have hcount_y : Nat.count (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 5) = n := by
      rw [hcount_f, hymod, hydiv]
      simp
      omega
    have hnth_y : Nat.nth (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) n = 7 * q + 5 := by
      have h := Nat.nth_count (p := fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) hp_y
      rw [hcount_y] at h
      exact h
    rw [hnth_y]
    simp
  · have hymod : (7 * q + 6) % 7 = 6 := by omega
    have hydiv : (7 * q + 6) / 7 = q := by omega
    have hp_y : (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 6) :=
      (hp_iff _).mpr (by omega)
    have hcount_y : Nat.count (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) (7 * q + 6) = n := by
      rw [hcount_f, hymod, hydiv]
      simp
      omega
    have hnth_y : Nat.nth (fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) n = 7 * q + 6 := by
      have h := Nat.nth_count (p := fun x : ℕ =>
        (∃ j, A047312.P13289201622885742958.f1 j = (x : ℤ)) ∨
        ∃ j, A047312.P13289201622885742958.f2 j = (x : ℤ)) hp_y
      rw [hcount_y] at h
      exact h
    rw [hnth_y]
    simp

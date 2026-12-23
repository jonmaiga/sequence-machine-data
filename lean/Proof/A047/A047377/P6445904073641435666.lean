import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(2*n)%7+n-1, n+3]` -/
theorem A047377.P6445904073641435666.correct : A047377.P6445904073641435666.Spec := by
  intro n
  have hp_iff : ∀ j, (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) j ↔ j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 4 ∨ j % 7 = 5 := by
    intro j
    have hnat : 2 * j % 7 < 4 ↔ j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 4 ∨ j % 7 = 5 := by
      have hm : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      have heq : (2 * j) % 7 = (2 * (j % 7)) % 7 := by simp [Nat.mul_mod]
      rcases hm with h | h | h | h | h | h | h <;> rw [heq, h] <;> norm_num
    have hlt : (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) j ↔ 2 * j % 7 < 4 := by
      simp only [P6445904073641435666.f1, P6445904073641435666.f2, SequenceMachineLib.memo_apply]
      have hj3 : ((j + 3 : ℕ) : ℤ) = (j : ℤ) + 3 := by simp
      rw [hj3]
      set r : ℕ := 2 * j % 7 with hr
      omega
    exact hlt.trans hnat
  have hcount_succ : ∀ t, Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (t + 1) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) t + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) t then 1 else 0) := by
    intro t
    simp [Nat.count_succ]
  have hcount7 : ∀ m, Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 7) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) m + 4 := by
    intro m
    have e6 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 7) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 6) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 6) then 1 else 0) := by
      have h := hcount_succ (m + 6)
      rwa [show m + 6 + 1 = m + 7 by omega] at h
    have e5 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 6) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 5) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 5) then 1 else 0) := by
      have h := hcount_succ (m + 5)
      rwa [show m + 5 + 1 = m + 6 by omega] at h
    have e4 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 5) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 4) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 4) then 1 else 0) := by
      have h := hcount_succ (m + 4)
      rwa [show m + 4 + 1 = m + 5 by omega] at h
    have e3 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 4) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 3) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 3) then 1 else 0) := by
      have h := hcount_succ (m + 3)
      rwa [show m + 3 + 1 = m + 4 by omega] at h
    have e2 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 3) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 2) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 2) then 1 else 0) := by
      have h := hcount_succ (m + 2)
      rwa [show m + 2 + 1 = m + 3 by omega] at h
    have e1 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 2) = Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 1) + (if (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (m + 1) then 1 else 0) := by
      have h := hcount_succ (m + 1)
      rwa [show m + 1 + 1 = m + 2 by omega] at h
    have e0 := hcount_succ m
    have hm7 : ∀ i : ℕ, (m + i) % 7 = (m % 7 + i % 7) % 7 := fun i => Nat.add_mod m i 7
    rw [e6, e5, e4, e3, e2, e1, e0]
    have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hm with h | h | h | h | h | h | h <;> simp [hp_iff, hm7, h] <;> omega
  have hp0 : (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 0 := (hp_iff 0).mpr (by norm_num)
  have hp1 : (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 1 := (hp_iff 1).mpr (by norm_num)
  have hp2 : ¬ (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 2 := by
    rw [hp_iff 2]
    norm_num
  have hp3 : ¬ (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 3 := by
    rw [hp_iff 3]
    norm_num
  have hp4 : (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 4 := (hp_iff 4).mpr (by norm_num)
  have hc0 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 0 = 0 := by simp
  have hc1 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 1 = 1 := by
    have h := hcount_succ 0
    rw [if_pos hp0] at h
    simpa using h
  have hc2 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 2 = 2 := by
    have h := hcount_succ 1
    rw [if_pos hp1, hc1] at h
    simpa using h
  have hc3 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 3 = 2 := by
    have h := hcount_succ 2
    rw [if_neg hp2, hc2] at h
    simpa using h
  have hc4 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 4 = 2 := by
    have h := hcount_succ 3
    rw [if_neg hp3, hc3] at h
    simpa using h
  have hc5 : Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) 5 = 3 := by
    have h := hcount_succ 4
    rw [if_pos hp4, hc4] at h
    simpa using h
  have hg4 : ∀ k, (k + 4) + (k + 4) / 2 + ((k + 4) + 2) / 4 = (k + k / 2 + (k + 2) / 4) + 7 := by
    intro k
    omega
  have hcount_g : ∀ k, Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (k + k / 2 + (k + 2) / 4) = k := by
    refine fun k => Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> first | exact hc0 | exact hc1 | exact hc4 | exact hc5
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
      rw [hg4, hcount7, ih k' (by omega)]
  have hp_g : ∀ k, (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (k + k / 2 + (k + 2) / 4) := by
    refine fun k => Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> apply (hp_iff _).mpr <;> norm_num
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
      have ih' := (hp_iff _).mp (ih k' (by omega))
      rw [hg4]
      refine (hp_iff _).mpr ?_
      have h7 : (k' + k' / 2 + (k' + 2) / 4 + 7) % 7 = (k' + k' / 2 + (k' + 2) / 4) % 7 := by omega
      rw [h7]
      exact ih'
  have hfloor2 : ∀ k : ℕ, ⌊(k : ℚ) / 2⌋ = ((k / 2 : ℕ) : ℤ) := by
    refine fun k => Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have ih' := ih k' (by omega)
      have e : (((k' + 2 : ℕ) : ℚ) / 2) = (k' : ℚ) / 2 + 1 := by
        push_cast
        ring
      rw [e, Int.floor_add_one, ih']
      have hd : (k' + 2) / 2 = k' / 2 + 1 := by omega
      simp [hd]
  have hfloor4 : ∀ k : ℕ, ⌊((k : ℤ) - 2 : ℚ) / 4⌋ = (((k + 2) / 4 : ℕ) : ℤ) - 1 := by
    refine fun k => Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
      have ih' := ih k' (by omega)
      have e : ((((k' + 4 : ℕ) : ℤ) - 2 : ℚ) / 4) = (((k' : ℤ) - 2 : ℚ) / 4) + 1 := by
        push_cast
        ring
      rw [e, Int.floor_add_one, ih']
      have hd : (k' + 4 + 2) / 4 = (k' + 2) / 4 + 1 := by omega
      rw [hd, Nat.cast_add, Nat.cast_one]
      ring
  have hRHS : A047377 (n + 1) = ((n + n / 2 + (n + 2) / 4 : ℕ) : ℤ) := by
    simp only [A047377, P13747638712742402340.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor2 n, hfloor4 n, Nat.cast_add, Nat.cast_add]
    ring
  have ha : P6445904073641435666.a n = Nat.nth (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) n := by
    simp [P6445904073641435666.a, SequenceMachineLib.nth_eq]
  have hnth : Nat.nth (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) n = n + n / 2 + (n + 2) / 4 := by
    calc Nat.nth (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) n = Nat.nth (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (Nat.count (fun j => P6445904073641435666.f1 j < (P6445904073641435666.f2 j : ℤ)) (n + n / 2 + (n + 2) / 4)) := by rw [hcount_g]
      _ = n + n / 2 + (n + 2) / 4 := by
        apply Nat.nth_count
        exact hp_g n
  rw [ha, hRHS, hnth]

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*∑[char[3*n]]+n` -/
theorem A047249.P1031129988395010468.correct : A047249.P1031129988395010468.Spec := by
  have hf2 : ∀ j, P1031129988395010468.f2 j = 3 * j := by
    intro j
    simp only [P1031129988395010468.f2, SequenceMachineLib.memo_apply]
  have hf1_pos : ∀ j, 3 ∣ j → P1031129988395010468.f1 j = 1 := by
    intro j hd
    obtain ⟨k, hk⟩ := hd
    have hex : ∃ t, P1031129988395010468.f2 t = j := by
      refine ⟨k, ?_⟩
      rw [hf2 k]
      exact hk.symm
    simp only [P1031129988395010468.f1, SequenceMachineLib.memo_apply]
    rw [if_pos hex]
  have hf1_neg : ∀ j, ¬ 3 ∣ j → P1031129988395010468.f1 j = 0 := by
    intro j hd
    have hnex : ¬ ∃ t, P1031129988395010468.f2 t = j := by
      rintro ⟨t, ht⟩
      apply hd
      rw [hf2 t] at ht
      exact ⟨t, ht.symm⟩
    simp only [P1031129988395010468.f1, SequenceMachineLib.memo_apply]
    rw [if_neg hnex]
  have hsum : ∀ n, (∑ j ∈ Finset.range (n + 1), P1031129988395010468.f1 j) = n / 3 + 1 := by
    intro n
    induction n with
    | zero =>
      simp [hf1_pos 0 (dvd_zero 3)]
    | succ n ih =>
      have hmod : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by
        have hlt := Nat.mod_lt (n + 1) (show 0 < 3 by norm_num)
        omega
      rw [Finset.sum_range_succ, ih]
      rcases hmod with hm | hm | hm
      · have hd : 3 ∣ (n + 1) := ⟨(n + 1) / 3, by omega⟩
        rw [hf1_pos (n + 1) hd]
        omega
      · have hnd : ¬ 3 ∣ (n + 1) := by
          rintro ⟨k, hk⟩
          omega
        rw [hf1_neg (n + 1) hnd]
        omega
      · have hnd : ¬ 3 ∣ (n + 1) := by
          rintro ⟨k, hk⟩
          omega
        rw [hf1_neg (n + 1) hnd]
        omega
  have ha_nat : ∀ n, P1031129988395010468.a n = 3 * (n / 3 + 1) + n := by
    intro n
    simp only [P1031129988395010468.a, SequenceMachineLib.memo_apply]
    rw [hsum n]
  have haZ : ∀ n, (P1031129988395010468.a n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + 3 + (n : ℤ) := by
    intro n
    rw [ha_nat n]
    push_cast
    ring
  have hB0 : A047249.P13199548698468958868.a 0 = 3 := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
  have hB1 : A047249.P13199548698468958868.a 1 = 4 := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
  have hB2 : A047249.P13199548698468958868.a 2 = 5 := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
  have hB3 : A047249.P13199548698468958868.a 3 = 9 := SequenceMachineLib.rec_of_lt ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
  have hBstep : ∀ n, 4 ≤ n → A047249.P13199548698468958868.a n = A047249.P13199548698468958868.a (n - 1) + A047249.P13199548698468958868.a (n - 3) - A047249.P13199548698468958868.a (n - 4) := by
    intro n hn
    have hlen : ([3, 4, 5, 9] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([3, 4, 5, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
    simp only [A047249.P13199548698468958868.a]
    rw [h]
    dsimp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have key : ∀ n, (P1031129988395010468.a n : ℤ) = A047249.P13199548698468958868.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [haZ, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        rw [hBstep n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega), haZ n, haZ (n - 1), haZ (n - 3), haZ (n - 4)]
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
          have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
          omega
        rcases hm with hm | hm | hm <;> omega
  intro n
  simp only [A047249, Nat.add_sub_cancel]
  exact key n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `sqrt(filter[n², #%5])` -/
theorem A047209.P11185193450369600294.correct : A047209.P11185193450369600294.Spec := by
  show ∀ n, P11185193450369600294.a n = (A047209 (n + 1) : ℝ)
  intro n
  have hf : ∀ j : ℕ, P11185193450369600294.f1 j = j ^ 2 := by
    intro j
    simp [P11185193450369600294.f1]
  have hchar : ∀ j : ℕ, P11185193450369600294.f1 j % 5 = 1 ↔ j % 5 = 1 ∨ j % 5 = 4 := by
    intro j
    rw [hf j]
    have hpow : j ^ 2 % 5 = (j % 5) ^ 2 % 5 := by
      rw [Nat.pow_mod]
    have hlt : j % 5 < 5 := Nat.mod_lt j (by norm_num)
    have hkey : ∀ r : ℕ, r < 5 → (r ^ 2 % 5 = 1 ↔ r = 1 ∨ r = 4) := by
      intro r hr
      interval_cases r <;> norm_num
    rw [hpow]
    exact hkey (j % 5) hlt
  have hp1 : ∀ m : ℕ, P11185193450369600294.f1 (5 * m + 1) % 5 = 1 := by
    intro m
    rw [hchar]
    exact Or.inl (by omega)
  have hp4 : ∀ m : ℕ, P11185193450369600294.f1 (5 * m + 4) % 5 = 1 := by
    intro m
    rw [hchar]
    exact Or.inr (by omega)
  have hp6 : ∀ m : ℕ, P11185193450369600294.f1 (5 * m + 6) % 5 = 1 := by
    intro m
    rw [hchar]
    exact Or.inl (by omega)
  have hnp0 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hnp2 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m + 2) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hnp3 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m + 3) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hnp5 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m + 5) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hnp7 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m + 7) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hnp8 : ∀ m : ℕ, ¬ P11185193450369600294.f1 (5 * m + 8) % 5 = 1 := by
    intro m
    rw [hchar]
    omega
  have hcount_pair : ∀ m : ℕ,
      Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 1) = 2 * m ∧
      Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 4) = 2 * m + 1 := by
    intro m
    induction m with
    | zero =>
        have hz0 : ¬ P11185193450369600294.f1 0 % 5 = 1 := by simp [hf 0]
        have hz1 : P11185193450369600294.f1 1 % 5 = 1 := by simp [hf 1]
        have hz2 : ¬ P11185193450369600294.f1 2 % 5 = 1 := by simp [hf 2]
        have hz3 : ¬ P11185193450369600294.f1 3 % 5 = 1 := by simp [hf 3]
        have c0 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) 1 = 0 := by
          rw [show (1 : ℕ) = 0 + 1 by ring, Nat.count_succ]
          simp [hz0]
        have c1 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) 2 = 1 := by
          rw [show (2 : ℕ) = 1 + 1 by ring, Nat.count_succ]
          simp [hz1, c0]
        have c2 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) 3 = 1 := by
          rw [show (3 : ℕ) = 2 + 1 by ring, Nat.count_succ]
          simp [hz2, c1]
        have c3 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) 4 = 1 := by
          rw [show (4 : ℕ) = 3 + 1 by ring, Nat.count_succ]
          simp [hz3, c2]
        constructor
        · simpa using c0
        · simpa using c3
    | succ m ih =>
        have s1 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 2) = 2 * m + 1 := by
          rw [show 5 * m + 2 = (5 * m + 1) + 1 by ring, Nat.count_succ]
          simp [hp1 m, ih.1]
        have s2 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 3) = 2 * m + 1 := by
          rw [show 5 * m + 3 = (5 * m + 2) + 1 by ring, Nat.count_succ]
          simp [hnp2 m, s1]
        have s3 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 4) = 2 * m + 1 := by
          rw [show 5 * m + 4 = (5 * m + 3) + 1 by ring, Nat.count_succ]
          simp [hnp3 m, s2]
        have s4 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 5) = 2 * m + 2 := by
          rw [show 5 * m + 5 = (5 * m + 4) + 1 by ring, Nat.count_succ]
          simp [hp4 m, s3]
        have s5 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 6) = 2 * m + 2 := by
          rw [show 5 * m + 6 = (5 * m + 5) + 1 by ring, Nat.count_succ]
          simp [hnp5 m, s4]
        have s6 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 7) = 2 * m + 3 := by
          rw [show 5 * m + 7 = (5 * m + 6) + 1 by ring, Nat.count_succ]
          simp [hp6 m, s5]
        have s7 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 8) = 2 * m + 3 := by
          rw [show 5 * m + 8 = (5 * m + 7) + 1 by ring, Nat.count_succ]
          simp [hnp7 m, s6]
        have s8 : Nat.count (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (5 * m + 9) = 2 * m + 3 := by
          rw [show 5 * m + 9 = (5 * m + 8) + 1 by ring, Nat.count_succ]
          simp [hnp8 m, s7]
        constructor
        · rw [show 5 * (m + 1) + 1 = 5 * m + 6 by ring, s5]
          ring
        · rw [show 5 * (m + 1) + 4 = 5 * m + 9 by ring, s8]
          ring
  have hnth_even : ∀ m : ℕ,
      SequenceMachineLib.nth (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (2 * m) = 5 * m + 1 := by
    intro m
    have h := Nat.nth_count (p := fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (hp1 m)
    rw [(hcount_pair m).1] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hnth_odd : ∀ m : ℕ,
      SequenceMachineLib.nth (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (2 * m + 1) = 5 * m + 4 := by
    intro m
    have h := Nat.nth_count (p := fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) (hp4 m)
    rw [(hcount_pair m).2] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have ha_eq : ∀ k : ℕ, P11185193450369600294.a k =
      ((SequenceMachineLib.nth (fun j : ℕ => P11185193450369600294.f1 j % 5 = 1) k : ℕ) : ℝ) := by
    intro k
    simp only [P11185193450369600294.a, SequenceMachineLib.memo_apply]
    rw [hf]
    push_cast
    exact Real.sqrt_sq (by exact_mod_cast Nat.zero_le _)
  have hb_step : ∀ k : ℕ, 2 ≤ k →
      A047209.P980479515713272986.a k = A047209.P980479515713272986.a (k - 2) + 5 := by
    intro k hk
    have hlen : [1, 4].length ≤ k := by simpa using hk
    have h := SequenceMachineLib.rec_of_le [1, 4] (fun n a => a (n - 2) + 5) hlen
    unfold A047209.P980479515713272986.a
    rw [h]
    simp [show k - 2 < k by omega]
  have hb0 : A047209.P980479515713272986.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5)
      (show (0 : ℕ) < [1, 4].length by decide)
    simpa [A047209.P980479515713272986.a] using h
  have hb1 : A047209.P980479515713272986.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 4] (fun n a => a (n - 2) + 5)
      (show (1 : ℕ) < [1, 4].length by decide)
    simpa [A047209.P980479515713272986.a] using h
  have hb_pair : ∀ m : ℕ,
      A047209.P980479515713272986.a (2 * m) = 5 * m + 1 ∧
      A047209.P980479515713272986.a (2 * m + 1) = 5 * m + 4 := by
    intro m
    induction m with
    | zero =>
        constructor
        · simpa using hb0
        · simpa using hb1
    | succ m ih =>
        constructor
        · rw [show 2 * (m + 1) = 2 * m + 2 by ring, hb_step (2 * m + 2) (by omega),
            show 2 * m + 2 - 2 = 2 * m by omega, ih.1]
          ring
        · rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
            hb_step ((2 * m + 1) + 2) (by omega), show (2 * m + 1) + 2 - 2 = 2 * m + 1 by omega, ih.2]
          ring
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, hm⟩ := hn
    have e : n = 2 * m := by omega
    rw [e]
    have hR : (A047209 (2 * m + 1) : ℝ) = ((5 * m + 1 : ℕ) : ℝ) := by
      simp [A047209, (hb_pair m).1, Nat.add_sub_cancel]
    rw [ha_eq (2 * m), hnth_even m, hR]
  · obtain ⟨m, hm⟩ := hn
    rw [hm]
    have hR : (A047209 (2 * m + 1 + 1) : ℝ) = ((5 * m + 4 : ℕ) : ℝ) := by
      simp [A047209, (hb_pair m).2, Nat.add_sub_cancel]
    rw [ha_eq (2 * m + 1), hnth_odd m, hR]

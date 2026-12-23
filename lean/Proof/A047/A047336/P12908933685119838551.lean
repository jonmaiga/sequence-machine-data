import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `sqrt(filter[n², #%7])` -/
theorem A047336.P12908933685119838551.correct : A047336.P12908933685119838551.Spec := by
  intro n
  have hchar : ∀ j : ℕ, P12908933685119838551.f1 j % 7 = 1 ↔ j % 7 = 1 ∨ j % 7 = 6 := by
    intro j
    have hf : P12908933685119838551.f1 j = j ^ 2 := by
      simp [P12908933685119838551.f1]
    have hsq : j ^ 2 % 7 = (j % 7) ^ 2 % 7 := by
      rw [pow_two, pow_two, Nat.mul_mod]
    have hlt : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hc : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
    rcases hc with h | h | h | h | h | h | h <;> rw [hf, hsq, h] <;> decide
  have hp1 : ∀ m : ℕ, P12908933685119838551.f1 (7 * m + 1) % 7 = 1 := by
    intro m
    rw [hchar]
    exact Or.inl (by omega)
  have hp6 : ∀ m : ℕ, P12908933685119838551.f1 (7 * m + 6) % 7 = 1 := by
    intro m
    rw [hchar]
    exact Or.inr (by omega)
  have hn0 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hn2 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m + 2) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hn3 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m + 3) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hn4 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m + 4) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hn5 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m + 5) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hn7 : ∀ m : ℕ, ¬ P12908933685119838551.f1 (7 * m + 7) % 7 = 1 := by
    intro m
    rw [hchar]
    omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 1) = 2 * m := by
    intro m
    induction m with
    | zero =>
      have hp0 : ¬ P12908933685119838551.f1 0 % 7 = 1 := by
        have h0 := hn0 0
        simpa using h0
      rw [show 7 * 0 + 1 = 0 + 1 by omega, Nat.count_succ]
      simp [hp0]
    | succ m ih =>
      have s1 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 2) = 2 * m + 1 := by
        rw [show 7 * m + 2 = (7 * m + 1) + 1 by omega, Nat.count_succ]
        simp [hp1 m, ih]
      have s2 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 3) = 2 * m + 1 := by
        rw [show 7 * m + 3 = (7 * m + 2) + 1 by omega, Nat.count_succ]
        simp [hn2 m, s1]
      have s3 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 4) = 2 * m + 1 := by
        rw [show 7 * m + 4 = (7 * m + 3) + 1 by omega, Nat.count_succ]
        simp [hn3 m, s2]
      have s4 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 5) = 2 * m + 1 := by
        rw [show 7 * m + 5 = (7 * m + 4) + 1 by omega, Nat.count_succ]
        simp [hn4 m, s3]
      have s5 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 6) = 2 * m + 1 := by
        rw [show 7 * m + 6 = (7 * m + 5) + 1 by omega, Nat.count_succ]
        simp [hn5 m, s4]
      have s6 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 7) = (2 * m + 1) + 1 := by
        rw [show 7 * m + 7 = (7 * m + 6) + 1 by omega, Nat.count_succ]
        simp [hp6 m, s5]
      have s7 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 8) = (2 * m + 1) + 1 := by
        rw [show 7 * m + 8 = (7 * m + 7) + 1 by omega, Nat.count_succ]
        simp [hn7 m, s6]
      rw [show 7 * (m + 1) + 1 = 7 * m + 8 by omega, s7]
      omega
  have hcount6 : ∀ m : ℕ, Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 6) = 2 * m + 1 := by
    intro m
    have s1 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 2) = 2 * m + 1 := by
      rw [show 7 * m + 2 = (7 * m + 1) + 1 by omega, Nat.count_succ]
      simp [hp1 m, hcount1 m]
    have s2 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 3) = 2 * m + 1 := by
      rw [show 7 * m + 3 = (7 * m + 2) + 1 by omega, Nat.count_succ]
      simp [hn2 m, s1]
    have s3 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 4) = 2 * m + 1 := by
      rw [show 7 * m + 4 = (7 * m + 3) + 1 by omega, Nat.count_succ]
      simp [hn3 m, s2]
    have s4 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 5) = 2 * m + 1 := by
      rw [show 7 * m + 5 = (7 * m + 4) + 1 by omega, Nat.count_succ]
      simp [hn4 m, s3]
    have s5 : Nat.count (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (7 * m + 6) = 2 * m + 1 := by
      rw [show 7 * m + 6 = (7 * m + 5) + 1 by omega, Nat.count_succ]
      simp [hn5 m, s4]
    exact s5
  have hnth_even : ∀ m : ℕ, SequenceMachineLib.nth (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (2 * m) = 7 * m + 1 := by
    intro m
    have h := Nat.nth_count (p := fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (hp1 m)
    rw [hcount1 m] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hnth_odd : ∀ m : ℕ, SequenceMachineLib.nth (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (2 * m + 1) = 7 * m + 6 := by
    intro m
    have h := Nat.nth_count (p := fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) (hp6 m)
    rw [hcount6 m] at h
    rw [SequenceMachineLib.nth_eq]
    exact h
  have hb0 : P15188184093084542706.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) (n := 0) (by decide)
    show SequenceMachineLib.rec ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) 0 = 1
    simpa using h
  have hb1 : P15188184093084542706.a 1 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) (n := 1) (by decide)
    show SequenceMachineLib.rec ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) 1 = 6
    simpa using h
  have hb_step : ∀ n : ℕ, 2 ≤ n → P15188184093084542706.a n = P15188184093084542706.a (n - 2) + 7 := by
    intro n hn
    have hlt : n - 2 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) (n := n) (by exact hn)
    show SequenceMachineLib.rec ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) n = SequenceMachineLib.rec ([1, 6] : List ℕ) (fun n a => a (n - 2) + 7) (n - 2) + 7
    rw [h]
    simp [hlt]
  have hb_pair : ∀ m : ℕ, P15188184093084542706.a (2 * m) = 7 * m + 1 ∧ P15188184093084542706.a (2 * m + 1) = 7 * m + 6 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hb0
      · simpa using hb1
    | succ m ih =>
      constructor
      · have hstep := hb_step (2 * (m + 1)) (by omega)
        rw [show 2 * (m + 1) - 2 = 2 * m by omega, ih.1] at hstep
        rw [hstep]
        omega
      · have hstep := hb_step (2 * (m + 1) + 1) (by omega)
        rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, ih.2] at hstep
        rw [hstep]
        omega
  have ha_eq : ∀ k : ℕ, P12908933685119838551.a k = (SequenceMachineLib.nth (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) k : ℝ) := by
    intro k
    simp only [P12908933685119838551.a, SequenceMachineLib.memo_apply]
    have hf : P12908933685119838551.f1 (SequenceMachineLib.nth (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) k) = (SequenceMachineLib.nth (fun j : ℕ => P12908933685119838551.f1 j % 7 = 1) k) ^ 2 := by
      simp [P12908933685119838551.f1]
    rw [hf]
    push_cast
    exact Real.sqrt_sq (by exact_mod_cast Nat.zero_le _)
  rcases Nat.even_or_odd n with hpar | hpar
  · obtain ⟨m, hm⟩ := hpar
    have hn2 : n = 2 * m := by omega
    rw [ha_eq n, hn2, hnth_even m]
    have hb := (hb_pair m).1
    simp [A047336, hb]
  · obtain ⟨m, hm⟩ := hpar
    rw [ha_eq n, hm, hnth_odd m]
    have hb := (hb_pair m).2
    simp [A047336, hb]

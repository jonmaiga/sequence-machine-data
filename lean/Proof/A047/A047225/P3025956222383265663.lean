import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, C(n, a(n-2)²)]` with `a(0)=0, a(1)=0` -/
theorem A047225.P3025956222383265663.correct : A047225.P3025956222383265663.Spec := by
  intro n
  have hf1all : ∀ j, P3025956222383265663.f1 j = 0 := by
    intro j
    simp [P3025956222383265663.f1]
  have hf2zero : P3025956222383265663.f2 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 0]
      (fun n g => Nat.choose n (g (n - 2) ^ 2)) (n := 0) (by norm_num)
    simpa [P3025956222383265663.f2] using h
  have hf2one : P3025956222383265663.f2 1 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 0]
      (fun n g => Nat.choose n (g (n - 2) ^ 2)) (n := 1) (by norm_num)
    simpa [P3025956222383265663.f2] using h
  have hf2rec : ∀ m, 2 ≤ m →
      P3025956222383265663.f2 m =
        Nat.choose m ((P3025956222383265663.f2 (m - 2)) ^ 2) := by
    intro m hm
    have hlt : m - 2 < m := by omega
    have h := SequenceMachineLib.rec_of_le [0, 0]
      (fun n g => Nat.choose n (g (n - 2) ^ 2)) (n := m) (by simpa using hm)
    simp only [P3025956222383265663.f2]
    rw [h]
    simp [hlt]
  have hBzero : P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1]
      (fun n g => g (n - 2) + 6) (n := 0) (by norm_num)
    simpa [P18263311134364995427.a] using h
  have hBone : P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1]
      (fun n g => g (n - 2) + 6) (n := 1) (by norm_num)
    simpa [P18263311134364995427.a] using h
  have hBrec : ∀ m, 2 ≤ m →
      P18263311134364995427.a m = P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    have hlt : m - 2 < m := by omega
    have h := SequenceMachineLib.rec_of_le [0, 1]
      (fun n g => g (n - 2) + 6) (n := m) (by simpa using hm)
    simp only [P18263311134364995427.a]
    rw [h]
    simp [hlt]
  have hf2form : ∀ m, P3025956222383265663.f2 m =
      if m % 6 < 2 then 0 else if m % 6 < 4 then 1 else m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 2
      · interval_cases m <;> norm_num [hf2zero, hf2one]
      · have hm2 : 2 ≤ m := by omega
        obtain ⟨x, rfl⟩ : ∃ x, m = x + 2 := ⟨m - 2, by omega⟩
        have hrecx := hf2rec (x + 2) (by omega)
        simp only [Nat.add_sub_cancel] at hrecx
        have ihx := ih x (by omega)
        have hlt6 : (x + 2) % 6 < 6 := Nat.mod_lt _ (by norm_num)
        have hcases : (x + 2) % 6 = 0 ∨ (x + 2) % 6 = 1 ∨ (x + 2) % 6 = 2 ∨
            (x + 2) % 6 = 3 ∨ (x + 2) % 6 = 4 ∨ (x + 2) % 6 = 5 := by omega
        rcases hcases with h | h | h | h | h | h
        · have hxmod : x % 6 = 4 := by omega
          have hprev : P3025956222383265663.f2 x = x := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_pos (show (x + 2) % 6 < 2 by omega)]
          apply Nat.choose_eq_zero_of_lt
          have hxge : 4 ≤ x := by omega
          nlinarith [hxge]
        · have hxmod : x % 6 = 5 := by omega
          have hprev : P3025956222383265663.f2 x = x := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_pos (show (x + 2) % 6 < 2 by omega)]
          apply Nat.choose_eq_zero_of_lt
          have hxge : 5 ≤ x := by omega
          nlinarith [hxge]
        · have hxmod : x % 6 = 0 := by omega
          have hprev : P3025956222383265663.f2 x = 0 := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_neg (show ¬ (x + 2) % 6 < 2 by omega),
            if_pos (show (x + 2) % 6 < 4 by omega)]
          simp
        · have hxmod : x % 6 = 1 := by omega
          have hprev : P3025956222383265663.f2 x = 0 := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_neg (show ¬ (x + 2) % 6 < 2 by omega),
            if_pos (show (x + 2) % 6 < 4 by omega)]
          simp
        · have hxmod : x % 6 = 2 := by omega
          have hprev : P3025956222383265663.f2 x = 1 := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_neg (show ¬ (x + 2) % 6 < 2 by omega),
            if_neg (show ¬ (x + 2) % 6 < 4 by omega)]
          simp
        · have hxmod : x % 6 = 3 := by omega
          have hprev : P3025956222383265663.f2 x = 1 := by simp [ihx, hxmod]
          rw [hrecx, hprev, if_neg (show ¬ (x + 2) % 6 < 2 by omega),
            if_neg (show ¬ (x + 2) % 6 < 4 by omega)]
          simp
  have hBform : ∀ m, P18263311134364995427.a m = 6 * (m / 2) + (m % 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 2
      · interval_cases m <;> norm_num [hBzero, hBone]
      · have hm2 : 2 ≤ m := by omega
        rw [hBrec m hm2, ih (m - 2) (by omega)]
        omega
  have hp_iff : ∀ j, (P3025956222383265663.f1 j = P3025956222383265663.f2 j) ↔
      j % 6 < 2 := by
    intro j
    rw [hf1all j, hf2form j]
    have hlt6 : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hcases : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨
        j % 6 = 4 ∨ j % 6 = 5 := by omega
    rcases hcases with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · have hj0 : (0 : ℕ) ≠ j := by omega
      simp [h, hj0]
    · have hj0 : (0 : ℕ) ≠ j := by omega
      simp [h, hj0]
  have hcount6 : ∀ k, Nat.count
      (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j) (6 * k) =
      2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp0 : P3025956222383265663.f1 (6 * k) =
          P3025956222383265663.f2 (6 * k) := (hp_iff _).mpr (by omega)
      have hp1p : P3025956222383265663.f1 (6 * k + 1) =
          P3025956222383265663.f2 (6 * k + 1) := (hp_iff _).mpr (by omega)
      have hp2n : ¬ P3025956222383265663.f1 (6 * k + 1 + 1) =
          P3025956222383265663.f2 (6 * k + 1 + 1) := by
        rw [hp_iff]
        omega
      have hp3n : ¬ P3025956222383265663.f1 (6 * k + 1 + 1 + 1) =
          P3025956222383265663.f2 (6 * k + 1 + 1 + 1) := by
        rw [hp_iff]
        omega
      have hp4n : ¬ P3025956222383265663.f1 (6 * k + 1 + 1 + 1 + 1) =
          P3025956222383265663.f2 (6 * k + 1 + 1 + 1 + 1) := by
        rw [hp_iff]
        omega
      have hp5n : ¬ P3025956222383265663.f1 (6 * k + 1 + 1 + 1 + 1 + 1) =
          P3025956222383265663.f2 (6 * k + 1 + 1 + 1 + 1 + 1) := by
        rw [hp_iff]
        omega
      have hexp : 6 * (k + 1) = 6 * k + 1 + 1 + 1 + 1 + 1 + 1 := by ring
      rw [hexp, Nat.count_succ, Nat.count_succ, Nat.count_succ,
        Nat.count_succ, Nat.count_succ, Nat.count_succ]
      simp [hp0, hp1p, hp2n, hp3n, hp4n, hp5n, ih, mul_add] <;> omega
  have hcount61 : ∀ k, Nat.count
      (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j)
      (6 * k + 1) = 2 * k + 1 := by
    intro k
    have hp0 : P3025956222383265663.f1 (6 * k) =
        P3025956222383265663.f2 (6 * k) := (hp_iff _).mpr (by omega)
    rw [Nat.count_succ]
    simp [hp0, hcount6 k]
  have hcountB : ∀ m, Nat.count
      (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j)
      (P18263311134364995427.a m) = m := by
    intro m
    rw [hBform m]
    by_cases hr : m % 2 = 0
    · rw [hr]
      simp only [add_zero]
      rw [hcount6 (m / 2)]
      omega
    · have hr1 : m % 2 = 1 := by omega
      rw [hr1, hcount61 (m / 2)]
      omega
  have hpB : ∀ m, P3025956222383265663.f1 (P18263311134364995427.a m) =
      P3025956222383265663.f2 (P18263311134364995427.a m) := by
    intro m
    apply (hp_iff _).mpr
    rw [hBform m]
    omega
  have hnth : ∀ m, Nat.nth
      (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j) m =
      P18263311134364995427.a m := by
    intro m
    have hnthcount : Nat.nth
        (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j)
        (Nat.count
          (fun j => P3025956222383265663.f1 j = P3025956222383265663.f2 j)
          (P18263311134364995427.a m)) =
        P18263311134364995427.a m := Nat.nth_count (hpB m)
    rw [hcountB m] at hnthcount
    exact hnthcount
  simp only [P3025956222383265663.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047225, Nat.add_sub_cancel]
  rw [hnth n]

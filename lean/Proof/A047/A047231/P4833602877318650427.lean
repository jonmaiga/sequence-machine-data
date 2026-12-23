import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, lcm(n, (n+1)%3)]` -/
theorem A047231.P4833602877318650427.correct : A047231.P4833602877318650427.Spec := by
  intro n
  have hpred : ∀ j : ℕ,
      (P4833602877318650427.f1 j = P4833602877318650427.f2 j) ↔
        j % 6 = 0 ∨ j % 6 = 3 ∨ j % 6 = 4 := by
    intro j
    have hj6 : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
    simp only [P4833602877318650427.f1, P4833602877318650427.f2,
      SequenceMachineLib.memo_apply]
    rcases hj6 with h | h | h | h | h | h
    · have hk : (j + 1) % 3 = 1 := by omega
      rw [hk]
      simp [h]
    · have hk : (j + 1) % 3 = 2 := by omega
      rw [hk]
      have hne : j ≠ Nat.lcm j 2 := by
        intro he
        have hdvd : 2 ∣ j := he ▸ Nat.dvd_lcm_right j 2
        obtain ⟨t, ht⟩ := hdvd
        omega
      simp [hne, h]
    · have hk : (j + 1) % 3 = 0 := by omega
      rw [hk]
      have hj0 : j ≠ 0 := by omega
      simp [hj0, h]
    · have hk : (j + 1) % 3 = 1 := by omega
      rw [hk]
      simp [h]
    · have hk : (j + 1) % 3 = 2 := by omega
      have hdvd : 2 ∣ j := ⟨j / 2, by omega⟩
      have heq : Nat.lcm j 2 = j :=
        Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl hdvd) (Nat.dvd_lcm_left _ _)
      rw [hk]
      simp [heq, h]
    · have hk : (j + 1) % 3 = 0 := by omega
      rw [hk]
      have hj0 : j ≠ 0 := by omega
      simp [hj0, h]
  have hcount : ∀ m : ℕ,
      Nat.count (fun j => P4833602877318650427.f1 j = P4833602877318650427.f2 j) m =
        m / 2 + (if m % 6 = 1 ∨ m % 6 = 5 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        by_cases hpm : (fun j => P4833602877318650427.f1 j =
            P4833602877318650427.f2 j) m
        · rw [if_pos hpm]
          have hm : m % 6 = 0 ∨ m % 6 = 3 ∨ m % 6 = 4 := (hpred m).mp hpm
          split_ifs <;> omega
        · rw [if_neg hpm]
          have hm : ¬ (m % 6 = 0 ∨ m % 6 = 3 ∨ m % 6 = 4) := by
            intro hh
            exact hpm ((hpred m).mpr hh)
          split_ifs <;> omega
  have hb : ∀ m : ℕ,
      ((2 * m + (if m % 3 = 1 then 1 else 0) : ℕ) : ℤ) =
        A047231.P5841339266927411318.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> norm_num [A047231.P5841339266927411318.a,
        SequenceMachineLib.rec_of_lt]
    · have hm4' : 4 ≤ m := by omega
      have ih1 := ih (m - 1) (by omega)
      have ih3 := ih (m - 3) (by omega)
      have ih4 := ih (m - 4) (by omega)
      have hrec : A047231.P5841339266927411318.a m =
          A047231.P5841339266927411318.a (m - 1) +
            A047231.P5841339266927411318.a (m - 3) -
            A047231.P5841339266927411318.a (m - 4) := by
        have hle : ([0, 3, 4, 6] : List ℤ).length ≤ m := by simpa using hm4'
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [(0 : ℤ), 3, 4, 6]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) hle
        simpa [A047231.P5841339266927411318.a,
          show m - 1 < m by omega, show m - 3 < m by omega,
          show m - 4 < m by omega] using h
      rw [hrec, ← ih1, ← ih3, ← ih4]
      split_ifs <;> omega
  have hgp : (fun j => P4833602877318650427.f1 j = P4833602877318650427.f2 j)
      (2 * n + (if n % 3 = 1 then 1 else 0)) := by
    apply (hpred _).mpr
    split_ifs <;> omega
  have hcount_g : Nat.count
      (fun j => P4833602877318650427.f1 j = P4833602877318650427.f2 j)
      (2 * n + (if n % 3 = 1 then 1 else 0)) = n := by
    rw [hcount]
    split_ifs <;> omega
  have hnthcount : Nat.nth
      (fun j => P4833602877318650427.f1 j = P4833602877318650427.f2 j)
      (Nat.count (fun j => P4833602877318650427.f1 j = P4833602877318650427.f2 j)
        (2 * n + (if n % 3 = 1 then 1 else 0))) =
      2 * n + (if n % 3 = 1 then 1 else 0) :=
    Nat.nth_count hgp
  rw [hcount_g] at hnthcount
  have hn_eq : P4833602877318650427.a n =
      2 * n + (if n % 3 = 1 then 1 else 0) := by
    simp only [P4833602877318650427.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnthcount
  rw [hn_eq]
  exact hb n

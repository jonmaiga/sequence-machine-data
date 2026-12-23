import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n+3, 6)]` -/
theorem A047263.P1036754559111196416.correct : A047263.P1036754559111196416.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j + 3) 6 = 0 ↔ ¬ 6 ∣ (j + 3) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j : ℕ, P1036754559111196416.f1 j = P1036754559111196416.f2 j ↔ j % 6 ≠ 3 := by
    intro j
    have hvj := hv j
    simp only [P1036754559111196416.f1, P1036754559111196416.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hd := hvj.mp h.symm
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 3) 6 = 0 := hvj.mpr (by omega)
      exact hv0.symm
  have hp_b : ∀ n : ℕ, (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j)
      (n + (n + 2) / 5) := by
    intro n
    show P1036754559111196416.f1 (n + (n + 2) / 5) =
      P1036754559111196416.f2 (n + (n + 2) / 5)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j)
      (n + (n + 2) / 5) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 2) % 5 = 4
      · have hb : (n + 1) + ((n + 1) + 2) / 5 = (n + (n + 2) / 5) + 2 := by omega
        have hmid : ¬ (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j)
            ((n + (n + 2) / 5) + 1) := by
          show ¬ P1036754559111196416.f1 ((n + (n + 2) / 5) + 1) =
            P1036754559111196416.f2 ((n + (n + 2) / 5) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + (n + 2) / 5) + 2 = ((n + (n + 2) / 5) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + ((n + 1) + 2) / 5 = (n + (n + 2) / 5) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j) n =
      n + (n + 2) / 5 := by
    intro n
    have hnc : Nat.nth
        (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j)
        (Nat.count (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j)
          (n + (n + 2) / 5)) = n + (n + 2) / 5 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  intro n
  have ha : P1036754559111196416.a n = SequenceMachineLib.nth
      (fun j => P1036754559111196416.f1 j = P1036754559111196416.f2 j) n := by
    simp [P1036754559111196416.a]
  rw [ha, hnth n]
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    have h1 : 5 * ((n + 2) / 5) ≤ n + 2 := by omega
    have h2 : n + 2 < 5 * (((n + 2) / 5) + 1) := by omega
    have h1q : (5 : ℚ) * (((n + 2) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 2 := by
      exact_mod_cast h1
    have h2q : (n : ℚ) + 2 < 5 * ((((n + 2) / 5 : ℕ) : ℚ) + 1) := by
      exact_mod_cast h2
    constructor <;> linarith
  simp only [A047263, A047263.P10177617567604490545.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  simp only [Nat.cast_add]
  ring

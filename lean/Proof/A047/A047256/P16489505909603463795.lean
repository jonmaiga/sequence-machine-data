import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n+2, 6)]` -/
theorem A047256.P16489505909603463795.correct : A047256.P16489505909603463795.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j + 2) 6 = 0 ↔ ¬ 6 ∣ (j + 2) := by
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
  have hp_iff : ∀ j : ℕ, P16489505909603463795.f1 j = P16489505909603463795.f2 j ↔ j % 6 ≠ 4 := by
    intro j
    have hvj := hv j
    simp only [P16489505909603463795.f1, P16489505909603463795.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hd := hvj.mp h.symm
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 2) 6 = 0 := hvj.mpr (by omega)
      exact hv0.symm
  have hp_b : ∀ n : ℕ, (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j)
      (n + (n + 1) / 5) := by
    intro n
    show P16489505909603463795.f1 (n + (n + 1) / 5) =
      P16489505909603463795.f2 (n + (n + 1) / 5)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j)
      (n + (n + 1) / 5) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 2) % 5 = 0
      · have hb : (n + 1) + ((n + 1) + 1) / 5 = (n + (n + 1) / 5) + 2 := by omega
        have hmid : ¬ (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j)
            ((n + (n + 1) / 5) + 1) := by
          show ¬ P16489505909603463795.f1 ((n + (n + 1) / 5) + 1) =
            P16489505909603463795.f2 ((n + (n + 1) / 5) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + (n + 1) / 5) + 2 = ((n + (n + 1) / 5) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + ((n + 1) + 1) / 5 = (n + (n + 1) / 5) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j) n =
      n + (n + 1) / 5 := by
    intro n
    have hnc : Nat.nth
        (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j)
        (Nat.count (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j)
          (n + (n + 1) / 5)) = n + (n + 1) / 5 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  intro n
  have ha : P16489505909603463795.a n = SequenceMachineLib.nth
      (fun j => P16489505909603463795.f1 j = P16489505909603463795.f2 j) n := by
    simp [P16489505909603463795.a]
  rw [ha, hnth n]
  have hfloor : ⌊((n : ℚ) + 1) / 5⌋ = (((n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : 5 * ((n + 1) / 5) ≤ n + 1 := by omega
      have h1q : (5 : ℚ) * (((n + 1) / 5 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
        exact_mod_cast h1
      simp only [Int.cast_natCast]
      linarith
    · have h2 : n + 1 < 5 * (((n + 1) / 5) + 1) := by omega
      have h2q : (n : ℚ) + 1 < 5 * ((((n + 1) / 5 : ℕ) : ℚ) + 1) := by
        exact_mod_cast h2
      simp only [Int.cast_natCast]
      linarith
  simp only [A047256, A047256.P10615447941484584023.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring

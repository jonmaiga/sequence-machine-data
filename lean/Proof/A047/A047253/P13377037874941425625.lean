import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n+6, 6)]` -/
theorem A047253.P13377037874941425625.correct : A047253.P13377037874941425625.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j + 6) 6 = 0 ↔ ¬ 6 ∣ (j + 6) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _
        intro hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j : ℕ, P13377037874941425625.f1 j = P13377037874941425625.f2 j ↔ j % 6 ≠ 0 := by
    intro j
    have hvj := hv j
    simp only [P13377037874941425625.f1, P13377037874941425625.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hv0 : SequenceMachineLib.valuation (j + 6) 6 = 0 := h.symm
      have hd := hvj.mp hv0
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 6) 6 = 0 := hvj.mpr (by omega)
      rw [hv0]
  have hp_b : ∀ n : ℕ, (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j)
      (n + 1 + n / 5) := by
    intro n
    show P13377037874941425625.f1 (n + 1 + n / 5) =
      P13377037874941425625.f2 (n + 1 + n / 5)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j)
      (n + 1 + n / 5) = n := by
    intro n
    induction n with
    | zero =>
      have h0 : ¬ (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j) 0 := by
        show ¬ P13377037874941425625.f1 0 = P13377037874941425625.f2 0
        rw [hp_iff]
        norm_num
      simp [Nat.count_succ, h0]
    | succ n ih =>
      by_cases hcase : (n + 1) % 5 = 0
      · have hb : (n + 1) + 1 + (n + 1) / 5 = (n + 1 + n / 5) + 2 := by omega
        have hmid : ¬ (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j)
            ((n + 1 + n / 5) + 1) := by
          show ¬ P13377037874941425625.f1 ((n + 1 + n / 5) + 1) =
            P13377037874941425625.f2 ((n + 1 + n / 5) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + 1 + n / 5) + 2 = ((n + 1 + n / 5) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + 1 + (n + 1) / 5 = (n + 1 + n / 5) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j) n =
      n + 1 + n / 5 := by
    intro n
    have hnc : Nat.nth
        (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j)
        (Nat.count (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j)
          (n + 1 + n / 5)) = n + 1 + n / 5 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  intro n
  have ha : P13377037874941425625.a n = SequenceMachineLib.nth
      (fun j => P13377037874941425625.f1 j = P13377037874941425625.f2 j) n := by
    simp [P13377037874941425625.a]
  rw [ha, hnth n]
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = ((n / 5 : ℕ) : ℤ) + 1 := by
    have h1 : 5 * (n / 5) ≤ n := by omega
    have h2 : n < 5 * (n / 5 + 1) := by omega
    have h1q : (5 : ℚ) * (((n / 5 : ℕ) : ℚ)) ≤ (n : ℚ) := by
      exact_mod_cast h1
    have h2q : (n : ℚ) < 5 * ((((n / 5 : ℕ) : ℚ)) + 1) := by
      exact_mod_cast h2
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    constructor <;> linarith
  have hRhs : A047253 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 5) / 5⌋ := by
    simp [A047253, A047253.P308557480160559524.a]
  rw [hRhs, hfloor]
  push_cast
  ring

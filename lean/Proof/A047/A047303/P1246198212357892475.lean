import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, val(n+2, 7)+n]` -/
theorem A047303.P1246198212357892475.correct : A047303.P1246198212357892475.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j + 2) 7 = 0 ↔ ¬ 7 ∣ (j + 2) := by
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
  have hp_iff : ∀ j : ℕ, P1246198212357892475.f1 j = P1246198212357892475.f2 j ↔ j % 7 ≠ 5 := by
    intro j
    have hvj := hv j
    simp only [P1246198212357892475.f1, P1246198212357892475.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hv0 : SequenceMachineLib.valuation (j + 2) 7 = 0 := by omega
      have hd := hvj.mp hv0
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 2) 7 = 0 := hvj.mpr (by omega)
      omega
  have hp_b : ∀ n : ℕ, (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j)
      (n + (n + 1) / 6) := by
    intro n
    show P1246198212357892475.f1 (n + (n + 1) / 6) =
      P1246198212357892475.f2 (n + (n + 1) / 6)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j)
      (n + (n + 1) / 6) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 1) % 6 = 5
      · have hb : (n + 1) + ((n + 1) + 1) / 6 = (n + (n + 1) / 6) + 2 := by omega
        have hmid : ¬ (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j)
            ((n + (n + 1) / 6) + 1) := by
          show ¬ P1246198212357892475.f1 ((n + (n + 1) / 6) + 1) =
            P1246198212357892475.f2 ((n + (n + 1) / 6) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + (n + 1) / 6) + 2 = ((n + (n + 1) / 6) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + ((n + 1) + 1) / 6 = (n + (n + 1) / 6) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j) n =
      n + (n + 1) / 6 := by
    intro n
    have hnc : Nat.nth
        (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j)
        (Nat.count (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j)
          (n + (n + 1) / 6)) = n + (n + 1) / 6 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hrec : ∀ n : ℕ, A047303.P14416991591289247689.a n =
      ((n + (n + 1) / 6 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 7
      · interval_cases n <;>
          norm_num [A047303.P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
      · have h7 : 7 ≤ n := by omega
        have hr := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (by simpa using h7)
        simp only [A047303.P14416991591289247689.a]
        rw [hr]
        simp only [show n - 1 < n by omega, show n - 6 < n by omega,
          show n - 7 < n by omega, if_true]
        change A047303.P14416991591289247689.a (n - 1) +
          A047303.P14416991591289247689.a (n - 6) -
          A047303.P14416991591289247689.a (n - 7) = _
        rw [ih (n - 1) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega)]
        have hnat : n + (n + 1) / 6 + ((n - 7) + ((n - 7 + 1) / 6)) =
            ((n - 1) + ((n - 1 + 1) / 6)) + ((n - 6) + ((n - 6 + 1) / 6)) := by omega
        have hnatZ : ((n + (n + 1) / 6 : ℕ) : ℤ) +
            (((n - 7) + ((n - 7 + 1) / 6) : ℕ) : ℤ) =
            (((n - 1) + ((n - 1 + 1) / 6) : ℕ) : ℤ) +
            (((n - 6) + ((n - 6 + 1) / 6) : ℕ) : ℤ) := by
          exact_mod_cast hnat
        linarith
  intro n
  have ha : P1246198212357892475.a n = SequenceMachineLib.nth
      (fun j => P1246198212357892475.f1 j = P1246198212357892475.f2 j) n := by
    simp [P1246198212357892475.a]
  rw [ha, hnth n]
  simp only [A047303, Nat.add_sub_cancel]
  exact (hrec n).symm

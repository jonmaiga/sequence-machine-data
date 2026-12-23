import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+2, 7)+n, n+1]` -/
theorem A047303.P13206096056538829955.correct : A047303.P13206096056538829955.Spec := by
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
      · intro _
        intro hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j : ℕ, P13206096056538829955.f1 j < P13206096056538829955.f2 j ↔ j % 7 ≠ 5 := by
    intro j
    simp only [P13206096056538829955.f1, P13206096056538829955.f2, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hv0 : SequenceMachineLib.valuation (j + 2) 7 = 0 := by omega
      have hd := (hv j).mp hv0
      omega
    · intro hmod
      have hv0 : SequenceMachineLib.valuation (j + 2) 7 = 0 := (hv j).mpr (by omega)
      omega
  have hp_b : ∀ n : ℕ, (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) (n + (n + 1) / 6) := by
    intro n
    show P13206096056538829955.f1 (n + (n + 1) / 6) < P13206096056538829955.f2 (n + (n + 1) / 6)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) (n + (n + 1) / 6) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hcase : (n + 2) % 6 = 0
      · have hb : (n + 1) + ((n + 1) + 1) / 6 = (n + (n + 1) / 6) + 2 := by omega
        have hmid : ¬ (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) ((n + (n + 1) / 6) + 1) := by
          show ¬ P13206096056538829955.f1 ((n + (n + 1) / 6) + 1) < P13206096056538829955.f2 ((n + (n + 1) / 6) + 1)
          rw [hp_iff]
          omega
        have e1 : (n + (n + 1) / 6) + 2 = ((n + (n + 1) / 6) + 1) + 1 := by omega
        rw [hb, e1, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have hb : (n + 1) + ((n + 1) + 1) / 6 = (n + (n + 1) / 6) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) n = n + (n + 1) / 6 := by
    intro n
    have hnc : Nat.nth (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) (Nat.count (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) (n + (n + 1) / 6)) = n + (n + 1) / 6 := Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hB : ∀ n : ℕ, A047303.P14416991591289247689.a n = ((n + (n + 1) / 6 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 7
      · interval_cases n <;> simp [A047303.P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
      · have hn7 : 7 ≤ n := by omega
        have hrec : A047303.P14416991591289247689.a n = A047303.P14416991591289247689.a (n - 1) + A047303.P14416991591289247689.a (n - 6) - A047303.P14416991591289247689.a (n - 7) := by
          simp only [A047303.P14416991591289247689.a]
          rw [SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 2, 3, 4, 6, 7] (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := n) hn7]
          simp [show n - 1 < n by omega, show n - 6 < n by omega, show n - 7 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega)]
        omega
  intro n
  have ha : P13206096056538829955.a n = SequenceMachineLib.nth (fun j => P13206096056538829955.f1 j < P13206096056538829955.f2 j) n := by
    simp [P13206096056538829955.a]
  rw [ha, hnth n]
  have hRhs : A047303 (n + 1) = A047303.P14416991591289247689.a n := by
    simp [A047303]
  rw [hRhs, hB n]

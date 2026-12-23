import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-2)+5` with `a(0)=2, a(1)=4` -/
theorem A047211.P9108253780575751313.correct : A047211.P9108253780575751313.Spec := by
  have ha0 : P9108253780575751313.a 0 = 2 := by
    show SequenceMachineLib.rec ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) 0 = 2
    simpa using SequenceMachineLib.rec_of_lt ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) (n := 0) (by decide)
  have ha1 : P9108253780575751313.a 1 = 4 := by
    show SequenceMachineLib.rec ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) 1 = 4
    simpa using SequenceMachineLib.rec_of_lt ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) (n := 1) (by decide)
  have hstep : ∀ n, 2 ≤ n → P9108253780575751313.a n = P9108253780575751313.a (n - 2) + 5 := by
    intro n hn
    have hlt : n - 2 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) (n := n) (by simpa using hn)
    show SequenceMachineLib.rec ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) n = SequenceMachineLib.rec ([2, 4] : List ℕ) (fun n (a : ℕ → ℕ) => a (n - 2) + 5) (n - 2) + 5
    rw [h]
    simp [hlt]
  have hA : ∀ k, A047211 (k + 2 + 1) = A047211 (k + 1) + 5 := by
    intro k
    simp only [A047211, A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [← Int.floor_add_intCast _ (5 : ℤ)]
    congr 1
    push_cast
    ring
  intro n
  induction n using Nat.strong_induction_on
  next n ih =>
    by_cases hn2 : 2 ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have ihk := ih k (by omega)
      have hstepk := hstep (k + 2) (by omega)
      simp only [Nat.add_sub_cancel] at hstepk
      rw [hstepk]
      push_cast
      rw [ihk, hA k]
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · norm_num [ha0, A047211, A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply]
      · norm_num [ha1, A047211, A047211.P10684365419196022645.a, SequenceMachineLib.memo_apply]

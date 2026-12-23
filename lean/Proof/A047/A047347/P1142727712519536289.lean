import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*floor(2*n/3)+n` -/
theorem A047347.P1142727712519536289.correct : A047347.P1142727712519536289.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047347 (m + 1) = P7840429224213069562.a m := by
    intro m
    simp [A047347]
  have hshift : ∀ m : ℕ, P1142727712519536289.a (m + 3) = P1142727712519536289.a m + 7 := by
    intro m
    have hfloor : ⌊2 * (((m + 3 : ℕ) : ℚ) / 3)⌋ = ⌊2 * ((m : ℚ) / 3)⌋ + 2 := by
      have hx : 2 * (((m + 3 : ℕ) : ℚ) / 3) = 2 * ((m : ℚ) / 3) + ((2 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [hx, Int.floor_add_intCast]
    simp only [P1142727712519536289.a, SequenceMachineLib.memo_apply]
    rw [hfloor]
    push_cast
    ring
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rw [hA n]
    by_cases hn : n < 4
    · have hrec := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
        (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
      simp only [P7840429224213069562.a]
      rw [hrec]
      interval_cases n <;> norm_num [P1142727712519536289.a]
    · push_neg at hn
      have hrec : P7840429224213069562.a n =
          P7840429224213069562.a (n - 1) + P7840429224213069562.a (n - 3) -
            P7840429224213069562.a (n - 4) := by
        have hstep := SequenceMachineLib.rec_of_le ([0, 1, 4, 7] : List ℤ)
          (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n)
          (by simpa using hn)
        have h1lt : n - 1 < n := by omega
        have h3lt : n - 3 < n := by omega
        have h4lt : n - 4 < n := by omega
        simpa [P7840429224213069562.a, h1lt, h3lt, h4lt] using hstep
      rw [hrec]
      have e1 : P7840429224213069562.a (n - 1) = P1142727712519536289.a (n - 1) := by
        have h := IH (n - 1) (by omega)
        rw [hA (n - 1)] at h
        exact h.symm
      have e3 : P7840429224213069562.a (n - 3) = P1142727712519536289.a (n - 3) := by
        have h := IH (n - 3) (by omega)
        rw [hA (n - 3)] at h
        exact h.symm
      have e4 : P7840429224213069562.a (n - 4) = P1142727712519536289.a (n - 4) := by
        have h := IH (n - 4) (by omega)
        rw [hA (n - 4)] at h
        exact h.symm
      rw [e1, e3, e4]
      have hs1 : P1142727712519536289.a n = P1142727712519536289.a (n - 3) + 7 := by
        have h := hshift (n - 3)
        have heq : n - 3 + 3 = n := by omega
        rwa [heq] at h
      have hs2 : P1142727712519536289.a (n - 1) = P1142727712519536289.a (n - 4) + 7 := by
        have h := hshift (n - 4)
        have heq : n - 4 + 3 = n - 1 := by omega
        rwa [heq] at h
      omega

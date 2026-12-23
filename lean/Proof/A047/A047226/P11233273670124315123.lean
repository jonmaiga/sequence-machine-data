import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-5)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3, a(4)=4, a(5)=6` -/
theorem A047226.P11233273670124315123.correct : A047226.P11233273670124315123.Spec := by
  have hshift : ∀ t : ℕ, ⌊(6 * (((t + 5 : ℕ) : ℚ))) / 5⌋ =
      ⌊(6 * (t : ℚ)) / 5⌋ + 6 := by
    intro t
    have heq : (6 * (((t + 5 : ℕ) : ℚ))) / 5 =
        (6 * (t : ℚ)) / 5 + ((6 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  have key : ∀ n : ℕ, P11233273670124315123.a n =
      ⌊(6 * (n : ℚ)) / 5⌋ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;>
          norm_num [P11233273670124315123.a, SequenceMachineLib.rec_of_lt]
      · have hn6 : 6 ≤ n := by omega
        have hrec : P11233273670124315123.a n =
            P11233273670124315123.a (n - 1) +
              P11233273670124315123.a (n - 5) -
              P11233273670124315123.a (n - 6) := by
          have hlen : ([0, 1, 2, 3, 4, 6] : List ℤ).length ≤ n := by
            simp [hn6]
          have h := SequenceMachineLib.rec_of_le
            ([0, 1, 2, 3, 4, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlen
          have h1 : n - 1 < n := by omega
          have h5 : n - 5 < n := by omega
          have h6 : n - 6 < n := by omega
          simpa [P11233273670124315123.a, h1, h5, h6] using h
        have hs1 : ⌊(6 * ((n - 1 : ℕ) : ℚ)) / 5⌋ =
            ⌊(6 * ((n - 6 : ℕ) : ℚ)) / 5⌋ + 6 := by
          have h := hshift (n - 6)
          rwa [show (n - 6) + 5 = n - 1 by omega] at h
        have hs2 : ⌊(6 * (n : ℚ)) / 5⌋ =
            ⌊(6 * ((n - 5 : ℕ) : ℚ)) / 5⌋ + 6 := by
          have h := hshift (n - 5)
          rwa [show (n - 5) + 5 = n by omega] at h
        rw [hrec, ih (n - 1) (by omega), ih (n - 5) (by omega),
          ih (n - 6) (by omega), hs1, hs2]
        omega
  show ∀ n : ℕ, P11233273670124315123.a n = A047226 (n + 1)
  intro n
  rw [key n]
  simp [A047226, P11855411915421839156.a]

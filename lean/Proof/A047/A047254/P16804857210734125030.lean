import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(gcd(3, n)-1)!+2*n` -/
theorem A047254.P16804857210734125030.correct : A047254.P16804857210734125030.Spec := by
  intro n
  have hform : ∀ k : ℕ, (P16804857210734125030.a k : ℤ) =
      2 * (k : ℤ) + 1 + (if 3 ∣ k then (1 : ℤ) else 0) := by
    intro k
    have ha : P16804857210734125030.a k =
        Nat.factorial ((Nat.gcd 3 k : ℤ) - 1).toNat + 2 * k := by
      simp [P16804857210734125030.a]
    by_cases h3 : 3 ∣ k
    · have hgcd : Nat.gcd 3 k = 3 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_left 3 k) (Nat.dvd_gcd dvd_rfl h3)
      have hf : Nat.factorial ((Nat.gcd 3 k : ℤ) - 1).toNat = 2 := by
        rw [hgcd]
        decide
      rw [ha, hf, if_pos h3]
      push_cast
      ring
    · have hgcd : Nat.gcd 3 k = 1 := by
        rcases (show Nat.Prime 3 by norm_num).eq_one_or_self_of_dvd (Nat.gcd 3 k)
            (Nat.gcd_dvd_left 3 k) with h | h
        · exact h
        · exfalso
          apply h3
          rw [← h]
          exact Nat.gcd_dvd_right 3 k
      have hf : Nat.factorial ((Nat.gcd 3 k : ℤ) - 1).toNat = 1 := by
        rw [hgcd]
        decide
      rw [ha, hf, if_neg h3]
      push_cast
      ring
  have hmain : ∀ n : ℕ, (P16804857210734125030.a n : ℤ) =
      SequenceMachineLib.rec ([2, 3, 5, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;>
          simp [hform] <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([2, 3, 5, 8] : List ℤ).length ≤ n := by
          simpa using hn4
        have h1 : n - 1 < n := by omega
        have h3 : n - 3 < n := by omega
        have h4 : n - 4 < n := by omega
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        rw [if_pos h1, if_pos h3, if_pos h4,
          ← ih (n - 1) h1, ← ih (n - 3) h3, ← ih (n - 4) h4,
          hform n, hform (n - 1), hform (n - 3), hform (n - 4)]
        split_ifs <;> omega
  simpa [A047254, A047254.P975492896153018350.a] using hmain n

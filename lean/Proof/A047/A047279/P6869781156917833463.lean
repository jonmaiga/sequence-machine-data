import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*floor((1+n)/4)+n` -/
theorem A047279.P6869781156917833463.correct : A047279.P6869781156917833463.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hf : ∀ m : ℕ, ⌊(1 + (m : ℚ)) / 4⌋ = (((1 + m) / 4 : ℕ) : ℤ) := by
      intro m
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      have hmodlt : (((1 + m) % 4 : ℕ) : ℚ) < 4 := by
        exact_mod_cast Nat.mod_lt (1 + m) (by norm_num)
      have hmodnn : (0 : ℚ) ≤ (((1 + m) % 4 : ℕ) : ℚ) := by positivity
      have hNat := Nat.div_add_mod (1 + m) 4
      have heq : (1 : ℚ) + (m : ℚ) =
          4 * (((1 + m) / 4 : ℕ) : ℚ) + (((1 + m) % 4 : ℕ) : ℚ) := by
        have h2 : ((4 * ((1 + m) / 4) + (1 + m) % 4 : ℕ) : ℚ) = ((1 + m : ℕ) : ℚ) := by
          exact_mod_cast hNat
        push_cast at h2
        linarith
      constructor <;> linarith
    have hLgen : ∀ m : ℕ, P6869781156917833463.a m =
        3 * (((1 + m) / 4 : ℕ) : ℤ) + (m : ℤ) := by
      intro m
      simp [P6869781156917833463.a, hf]
    have hRgen : ∀ m : ℕ, A047279 (m + 1) = P18291416891113894150.a m := by
      intro m
      simp [A047279]
    have hs0 : P18291416891113894150.a 0 = 0 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 0 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hs1 : P18291416891113894150.a 1 = 1 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 1 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hs2 : P18291416891113894150.a 2 = 2 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 2 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hs3 : P18291416891113894150.a 3 = 6 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 3 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    have hs4 : P18291416891113894150.a 4 = 7 := by
      have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
        (show 4 < ([0, 1, 2, 6, 7] : List ℤ).length by decide)
      simpa [P18291416891113894150.a] using h
    rw [hLgen n, hRgen n]
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [hs0, hs1, hs2, hs3, hs4]
    · have hn5 : 5 ≤ n := by omega
      have hrec : P18291416891113894150.a n =
          P18291416891113894150.a (n - 1) + P18291416891113894150.a (n - 4) -
            P18291416891113894150.a (n - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
          (show ([0, 1, 2, 6, 7] : List ℤ).length ≤ n by simp; omega)
        have e1 : n - 1 < n := by omega
        have e4 : n - 4 < n := by omega
        have e5 : n - 5 < n := by omega
        simpa [P18291416891113894150.a, e1, e4, e5] using h
      have ihb : ∀ k : ℕ, k < n → P18291416891113894150.a k =
          3 * (((1 + k) / 4 : ℕ) : ℤ) + (k : ℤ) := by
        intro k hk
        rw [← hRgen k, ← ih k hk, hLgen k]
      rw [hrec, ihb (n - 1) (by omega), ihb (n - 4) (by omega), ihb (n - 5) (by omega)]
      have e1 : 1 + (n - 1) = n := by omega
      have e4 : 1 + (n - 4) = n - 3 := by omega
      have e5 : 1 + (n - 5) = n - 4 := by omega
      rw [e1, e4, e5]
      omega

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[xor(3, n-2), n]+n` -/
theorem A047386.P340849509658914772.correct : A047386.P340849509658914772.Spec := by
  have hp : ∀ j : ℕ, (Int.xor 3 ((j : ℤ) - 2) < (j : ℤ)) ↔ j % 4 ≠ 2 := by
    intro j
    by_cases hj : j < 2
    · interval_cases j <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have hsub : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by push_cast; ring
      have hxor : Int.xor 3 (k : ℤ) = (((3 ^^^ k : ℕ)) : ℤ) := by exact rfl
      have hdiv : (3 ^^^ k) / 4 = k / 4 := by
        have h := @Nat.xor_div_two_pow 3 k 2
        simpa using h
      have hmod : (3 ^^^ k) % 4 = 3 ^^^ (k % 4) := by
        simpa using @Nat.xor_mod_two_pow 3 k 2
      have hnat : (3 ^^^ k < k + 2) ↔ k % 4 ≠ 0 := by
        rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hr | hr | hr | hr
        · have hx : (3 ^^^ k) % 4 = 3 := by simp [hmod, hr]
          omega
        · have hx : (3 ^^^ k) % 4 = 2 := by simp [hmod, hr]
          omega
        · have hx : (3 ^^^ k) % 4 = 1 := by simp [hmod, hr]
          omega
        · have hx : (3 ^^^ k) % 4 = 0 := by simp [hmod, hr]
          omega
      rw [hsub, hxor]
      constructor
      · intro h
        have h' : 3 ^^^ k < k + 2 := by exact_mod_cast h
        have hk0 := hnat.mp h'
        omega
      · intro h
        have h' : 3 ^^^ k < k + 2 := hnat.mpr (by omega)
        exact_mod_cast h'
  have hcount : ∀ m : ℕ, Nat.count (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ)) m
      = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 4 = 2
      · have hpm : ¬ (Int.xor 3 ((m : ℤ) - 2) < (m : ℤ)) := by simp [hp m, hm]
        rw [if_neg hpm]
        omega
      · have hpm : Int.xor 3 ((m : ℤ) - 2) < (m : ℤ) := (hp m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth : ∀ n : ℕ, Nat.nth (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ)) n
      = n + (n + 1) / 3 := by
    intro n
    have hcb : Nat.count (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ))
        (n + (n + 1) / 3) = n := by
      rw [hcount]
      omega
    have hpb : Int.xor 3 (((n + (n + 1) / 3 : ℕ) : ℤ) - 2)
        < ((n + (n + 1) / 3 : ℕ) : ℤ) := (hp _).mpr (by omega)
    have h : Nat.nth (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ))
        (Nat.count (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ)) (n + (n + 1) / 3))
        = n + (n + 1) / 3 := Nat.nth_count hpb
    rw [hcb] at h
    exact h
  have hc : ∀ n : ℕ, A047386.P2577178386288031813.a n
      = ((2 * n + (n + 1) / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;>
          norm_num [A047386.P2577178386288031813.a, SequenceMachineLib.rec_of_lt]
      · have hrec : A047386.P2577178386288031813.a n
            = A047386.P2577178386288031813.a (n - 1)
              + A047386.P2577178386288031813.a (n - 3)
              - A047386.P2577178386288031813.a (n - 4) := by
          have hlen : ([0, 2, 5, 7] : List ℤ).length ≤ n := by
            simp
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simpa [A047386.P2577178386288031813.a, show n - 1 < n by omega,
            show n - 3 < n by omega, show n - 4 < n by omega] using h
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        omega
  intro n
  have ha : P340849509658914772.a n = Nat.nth (fun j => Int.xor 3 ((j : ℤ) - 2) < (j : ℤ)) n + n := rfl
  have hrhs : A047386 (n + 1) = ((2 * n + (n + 1) / 3 : ℕ) : ℤ) := hc n
  rw [ha, hnth n, hrhs]
  exact_mod_cast (by ring : n + (n + 1) / 3 + n = 2 * n + (n + 1) / 3)

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, (n+3)%6+n]` -/
theorem A047240.P5889093079579782342.correct : A047240.P5889093079579782342.Spec := by
  intro n
  have hp_all : ∀ m : ℕ, (fun j => j + 2 < (j + 3) % 6 + j) (m + 3 * (m / 3)) := by
    intro m
    show m + 3 * (m / 3) + 2 < (m + 3 * (m / 3) + 3) % 6 + (m + 3 * (m / 3))
    omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => j + 2 < (j + 3) % 6 + j) (m + 3 * (m / 3)) = m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      show Nat.count (fun j => j + 2 < (j + 3) % 6 + j) ((n + 1) + 3 * ((n + 1) / 3)) = n + 1
      have hpn := hp_all n
      by_cases hr : n % 3 = 2
      · have h1 : ¬ (fun j => j + 2 < (j + 3) % 6 + j) (n + 3 * (n / 3) + 1) := by
          show ¬ (n + 3 * (n / 3) + 1 + 2 < (n + 3 * (n / 3) + 1 + 3) % 6 + (n + 3 * (n / 3) + 1))
          omega
        have h2 : ¬ (fun j => j + 2 < (j + 3) % 6 + j) (n + 3 * (n / 3) + 1 + 1) := by
          show ¬ (n + 3 * (n / 3) + 1 + 1 + 2 < (n + 3 * (n / 3) + 1 + 1 + 3) % 6 + (n + 3 * (n / 3) + 1 + 1))
          omega
        have h3 : ¬ (fun j => j + 2 < (j + 3) % 6 + j) (n + 3 * (n / 3) + 1 + 1 + 1) := by
          show ¬ (n + 3 * (n / 3) + 1 + 1 + 1 + 2 < (n + 3 * (n / 3) + 1 + 1 + 1 + 3) % 6 + (n + 3 * (n / 3) + 1 + 1 + 1))
          omega
        have hq : (n + 1) + 3 * ((n + 1) / 3) = n + 3 * (n / 3) + 1 + 1 + 1 + 1 := by omega
        rw [hq, Nat.count_succ, if_neg h3, Nat.count_succ, if_neg h2, Nat.count_succ, if_neg h1, Nat.count_succ, if_pos hpn, ih] <;> omega
      · have hq : (n + 1) + 3 * ((n + 1) / 3) = n + 3 * (n / 3) + 1 := by omega
        rw [hq, Nat.count_succ, if_pos hpn, ih] <;> omega
  have hnth : Nat.nth (fun j => j + 2 < (j + 3) % 6 + j) n = n + 3 * (n / 3) := by
    have h := Nat.nth_count (p := fun j => j + 2 < (j + 3) % 6 + j) (hp_all n)
    rw [hcount n] at h
    exact h
  have ha : P5889093079579782342.a n = n + 3 * (n / 3) := by
    exact hnth
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hleQ : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by
        have hle : n / 3 * 3 ≤ n := by omega
        exact_mod_cast hle
      simp only [Int.cast_natCast]
      linarith
    · have hltQ : (n : ℚ) < (((n / 3 : ℕ) : ℚ) + 1) * 3 := by
        have hlt : n < (n / 3 + 1) * 3 := by omega
        exact_mod_cast hlt
      simp only [Int.cast_natCast]
      linarith
  rw [ha]
  simp only [A047240.P12426326229461583847.a, SequenceMachineLib.memo_apply, A047240, Nat.add_sub_cancel]
  rw [hfloor]
  simp <;> ring

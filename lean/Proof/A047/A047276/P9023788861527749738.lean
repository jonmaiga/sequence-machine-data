import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(2*n/7)]` -/
theorem A047276.P9023788861527749738.correct : A047276.P9023788861527749738.Spec := by
  have hf0 : ∀ j : ℕ, P9023788861527749738.f1 j =
      SequenceMachineLib.roundAway ((2 * j : ℚ) / 7) := fun j => rfl
  have hround : ∀ j : ℕ, SequenceMachineLib.roundAway ((2 * j : ℚ) / 7) =
      (((4 * j + 7) / 14 : ℕ) : ℤ) := by
    intro j
    unfold SequenceMachineLib.roundAway
    rw [if_pos (show (0 : ℚ) ≤ (2 * j : ℚ) / 7 by positivity)]
    have hx2 : (2 * (j : ℚ)) / 7 + 1 / 2 = (4 * (j : ℚ) + 7) / 14 := by ring
    rw [hx2, Int.floor_eq_iff]
    set m := (4 * j + 7) / 14 with hm
    have h1nat : m * 14 ≤ 4 * j + 7 := by omega
    have h2nat : 4 * j + 7 < (m + 1) * 14 := by omega
    have h1 : (m : ℚ) * 14 ≤ 4 * (j : ℚ) + 7 := by exact_mod_cast h1nat
    have h2 : 4 * (j : ℚ) + 7 < ((m : ℚ) + 1) * 14 := by exact_mod_cast h2nat
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  have hf : ∀ j : ℕ, P9023788861527749738.f1 j =
      (((4 * j + 7) / 14 : ℕ) : ℤ) := by
    intro j
    rw [hf0 j, hround j]
  have hp : ∀ n j : ℕ, ((n : ℤ) < P9023788861527749738.f1 j) ↔
      (7 * n + 5) / 2 ≤ j := by
    intro n j
    rw [hf j]
    omega
  have ha0 : ∀ n : ℕ, P9023788861527749738.a n =
      SequenceMachineLib.nth (fun j => (n : ℤ) < P9023788861527749738.f1 j) 0 := fun n => rfl
  have ha : ∀ n : ℕ, P9023788861527749738.a n = (7 * n + 5) / 2 := by
    intro n
    have hpt : (n : ℤ) < P9023788861527749738.f1 ((7 * n + 5) / 2) :=
      (hp n _).mpr (by omega)
    have hmin : ∀ j : ℕ, j < (7 * n + 5) / 2 → ¬ (n : ℤ) < P9023788861527749738.f1 j := by
      intro j hj
      rw [hp n j]
      omega
    have hcount_gen : ∀ m : ℕ, (∀ j : ℕ, j < m → ¬ (n : ℤ) < P9023788861527749738.f1 j) →
        Nat.count (fun j => (n : ℤ) < P9023788861527749738.f1 j) m = 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 : Nat.count (fun j => (n : ℤ) < P9023788861527749738.f1 j) m = 0 :=
          ih (fun j hj => hm j (by omega))
        have h2 : ¬ (n : ℤ) < P9023788861527749738.f1 m := hm m (by omega)
        simp [Nat.count_succ, h1, h2]
    have hcount : Nat.count (fun j => (n : ℤ) < P9023788861527749738.f1 j)
        ((7 * n + 5) / 2) = 0 := hcount_gen _ hmin
    have hnth : SequenceMachineLib.nth (fun j => (n : ℤ) < P9023788861527749738.f1 j) 0 =
        (7 * n + 5) / 2 := by
      have h := Nat.nth_count (p := fun j => (n : ℤ) < P9023788861527749738.f1 j) hpt
      rw [hcount] at h
      rw [SequenceMachineLib.nth_eq]
      exact h
    rw [ha0 n]
    exact hnth
  have hb0 : A047276.P16660168488954150378.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := 0) (by simp)
    simpa [A047276.P16660168488954150378.a] using h
  have hstep : ∀ n : ℕ, 1 ≤ n → A047276.P16660168488954150378.a n =
      (7 * (n + 1) : ℤ) - A047276.P16660168488954150378.a (n - 1) - 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [2]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 6) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [A047276.P16660168488954150378.a, hlt] using h
  have hformula : ∀ n : ℕ, A047276.P16660168488954150378.a n =
      (((7 * n + 5) / 2 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [hb0]
      norm_num
    | succ k ih =>
      rw [hstep (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih]
      omega
  intro n
  rw [ha n]
  simp only [A047276, Nat.add_sub_cancel]
  exact (hformula n).symm

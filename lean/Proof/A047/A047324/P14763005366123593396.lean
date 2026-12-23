import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=0, a(1)=2, a(2)=3, a(3)=1, a(4)=1` -/
theorem A047324.P14763005366123593396.correct : A047324.P14763005366123593396.Spec := by
  intro n
  have hf0 : P14763005366123593396.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (0 : ℕ) < ([0, 2, 3, 1, 1] : List ℕ).length by decide)
    simpa [P14763005366123593396.f1] using h
  have hf1 : P14763005366123593396.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (1 : ℕ) < ([0, 2, 3, 1, 1] : List ℕ).length by decide)
    simpa [P14763005366123593396.f1] using h
  have hf2 : P14763005366123593396.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (2 : ℕ) < ([0, 2, 3, 1, 1] : List ℕ).length by decide)
    simpa [P14763005366123593396.f1] using h
  have hf3 : P14763005366123593396.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (3 : ℕ) < ([0, 2, 3, 1, 1] : List ℕ).length by decide)
    simpa [P14763005366123593396.f1] using h
  have hf4 : P14763005366123593396.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (4 : ℕ) < ([0, 2, 3, 1, 1] : List ℕ).length by decide)
    simpa [P14763005366123593396.f1] using h
  have hb0 : P9945342899433440755.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)
    simpa [P9945342899433440755.a] using h
  have hb1 : P9945342899433440755.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)
    simpa [P9945342899433440755.a] using h
  have hb2 : P9945342899433440755.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)
    simpa [P9945342899433440755.a] using h
  have hb3 : P9945342899433440755.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)
    simpa [P9945342899433440755.a] using h
  have hb4 : P9945342899433440755.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([0, 2, 5, 6, 7] : List ℤ).length by decide)
    simpa [P9945342899433440755.a] using h
  have hf_step : ∀ m, 5 ≤ m →
      P14763005366123593396.f1 m = Nat.gcd 6 (P14763005366123593396.f1 (m - 4)) := by
    intro m hm
    have hlt : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show ([0, 2, 3, 1, 1] : List ℕ).length ≤ m by
        simp only [List.length_cons, List.length_nil]; omega)
    simpa [hlt, P14763005366123593396.f1] using h
  have hb_step : ∀ m, 5 ≤ m →
      P9945342899433440755.a m =
        P9945342899433440755.a (m - 1) + P9945342899433440755.a (m - 4) -
          P9945342899433440755.a (m - 5) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h4 : m - 4 < m := by omega
    have h5 : m - 5 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show ([0, 2, 5, 6, 7] : List ℤ).length ≤ m by
        simp only [List.length_cons, List.length_nil]; omega)
    simpa [h1, h4, h5, P9945342899433440755.a] using h
  have ha_succ : ∀ k, P14763005366123593396.a (k + 1) =
      P14763005366123593396.a k + P14763005366123593396.f1 (k + 1) := by
    intro k
    simp [P14763005366123593396.a, Finset.sum_range_succ]
  have ha0 : P14763005366123593396.a 0 = 0 := by
    simp [P14763005366123593396.a, hf0]
  have ha1 : P14763005366123593396.a 1 = 2 := by
    simp [P14763005366123593396.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P14763005366123593396.a 2 = 5 := by
    simp [P14763005366123593396.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P14763005366123593396.a 3 = 6 := by
    simp [P14763005366123593396.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha4 : P14763005366123593396.a 4 = 7 := by
    simp [P14763005366123593396.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hfdiv : ∀ m, 1 ≤ m → P14763005366123593396.f1 m ∣ 6 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm5 : m < 5
      · interval_cases m
        · rw [hf1]
          decide
        · rw [hf2]
          decide
        · rw [hf3]
          decide
        · rw [hf4]
          decide
      · have hm5' : 5 ≤ m := by omega
        rw [hf_step m hm5']
        exact Nat.gcd_dvd_left 6 _
  have hmain : ∀ n, (P14763005366123593396.a n : ℤ) =
      P9945342899433440755.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n
        · simp [ha0, hb0]
        · simp [ha1, hb1]
        · simp [ha2, hb2]
        · simp [ha3, hb3]
        · simp [ha4, hb4]
      · have hn5' : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ha_n : P14763005366123593396.a n =
            P14763005366123593396.a (n - 1) + P14763005366123593396.f1 n := by
          have h := ha_succ (n - 1)
          have hidx : (n - 1) + 1 = n := by omega
          rw [hidx] at h
          exact h
        have ha_m4 : P14763005366123593396.a (n - 4) =
            P14763005366123593396.a (n - 5) + P14763005366123593396.f1 (n - 4) := by
          have h := ha_succ (n - 5)
          have hidx : (n - 5) + 1 = n - 4 := by omega
          rw [hidx] at h
          exact h
        have hf_eq : P14763005366123593396.f1 n =
            P14763005366123593396.f1 (n - 4) := by
          rw [hf_step n hn5']
          apply Nat.dvd_antisymm
          · exact Nat.gcd_dvd_right 6 _
          · exact Nat.dvd_gcd (hfdiv (n - 4) (by omega)) (dvd_refl _)
        have hfn_cast : (P14763005366123593396.f1 n : ℤ) =
            (P14763005366123593396.f1 (n - 4) : ℤ) := by
          rw [hf_eq]
        have ha_cast : (P14763005366123593396.a n : ℤ) =
            (P14763005366123593396.a (n - 1) : ℤ) +
              (P14763005366123593396.f1 n : ℤ) := by
          simp [ha_n]
        have ha4_cast : (P14763005366123593396.a (n - 4) : ℤ) =
            (P14763005366123593396.a (n - 5) : ℤ) +
              (P14763005366123593396.f1 (n - 4) : ℤ) := by
          simp [ha_m4]
        rw [ha_cast, hb_step n hn5', ih1, hfn_cast, ← ih4, ← ih5, ha4_cast]
        ring
  simpa [A047324] using hmain n

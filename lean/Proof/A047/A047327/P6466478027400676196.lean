import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+3-(2*n)²%7]` -/
theorem A047327.P6466478027400676196.correct : A047327.P6466478027400676196.Spec := by
  intro n
  have hmod7 : ∀ n : ℕ, (2 * n) ^ 2 % 7 = (2 * (n % 7)) ^ 2 % 7 := by
    intro n
    have h1 : (2 * n) % 7 = (2 * (n % 7)) % 7 := by
      rw [Nat.mul_mod, Nat.mul_mod, Nat.mod_mod]
    calc (2 * n) ^ 2 % 7 = ((2 * n) % 7) ^ 2 % 7 := Nat.pow_mod _ _ _
      _ = ((2 * (n % 7)) % 7) ^ 2 % 7 := by rw [h1]
      _ = (2 * (n % 7)) ^ 2 % 7 := (Nat.pow_mod _ _ _).symm
  have hf_gen : ∀ n : ℕ, P6466478027400676196.f1 n =
      (n : ℤ) + 3 - (((2 * (n % 7)) ^ 2 % 7 : ℕ) : ℤ) := by
    intro n
    simp only [P6466478027400676196.f1, SequenceMachineLib.memo_apply]
    rw [hmod7 n]
  have hf0 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k) = 7 * (k : ℤ) + 3 := by
    intro k
    rw [hf_gen (7 * k), show (7 * k) % 7 = 0 by omega,
      show (2 * 0) ^ 2 % 7 = 0 by decide]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 1) = 7 * (k : ℤ) := by
    intro k
    rw [hf_gen (7 * k + 1), show (7 * k + 1) % 7 = 1 by omega,
      show (2 * 1) ^ 2 % 7 = 4 by decide]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 2) = 7 * (k : ℤ) + 3 := by
    intro k
    rw [hf_gen (7 * k + 2), show (7 * k + 2) % 7 = 2 by omega,
      show (2 * 2) ^ 2 % 7 = 2 by decide]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 3) = 7 * (k : ℤ) + 5 := by
    intro k
    rw [hf_gen (7 * k + 3), show (7 * k + 3) % 7 = 3 by omega,
      show (2 * 3) ^ 2 % 7 = 1 by decide]
    push_cast
    ring
  have hf4 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 4) = 7 * (k : ℤ) + 6 := by
    intro k
    rw [hf_gen (7 * k + 4), show (7 * k + 4) % 7 = 4 by omega,
      show (2 * 4) ^ 2 % 7 = 1 by decide]
    push_cast
    ring
  have hf5 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 5) = 7 * (k : ℤ) + 6 := by
    intro k
    rw [hf_gen (7 * k + 5), show (7 * k + 5) % 7 = 5 by omega,
      show (2 * 5) ^ 2 % 7 = 2 by decide]
    push_cast
    ring
  have hf6 : ∀ k : ℕ, P6466478027400676196.f1 (7 * k + 6) = 7 * (k : ℤ) + 5 := by
    intro k
    rw [hf_gen (7 * k + 6), show (7 * k + 6) % 7 = 6 by omega,
      show (2 * 6) ^ 2 % 7 = 4 by decide]
    push_cast
    ring
  have hf_le : ∀ n : ℕ, P6466478027400676196.f1 n ≤ (n : ℤ) + 3 := by
    intro n
    rw [hf_gen n]
    omega
  have hP : ∀ j : ℕ, (∀ l < j, P6466478027400676196.f1 l < P6466478027400676196.f1 j) ↔
      (j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 7 ∧ j = 7 * k + r :=
      ⟨j / 7, j % 7, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 7).symm⟩
    interval_cases r
    · simp only [add_zero]
      constructor
      · intro _
        exact Or.inl (by omega)
      · intro _ l hl
        rw [hf0 k]
        have hle := hf_le l
        have hlz : (l : ℤ) < 7 * (k : ℤ) := by exact_mod_cast hl
        omega
    · constructor
      · intro hlt
        exfalso
        have hlt' := hlt (7 * k) (by omega)
        rw [hf0 k, hf1 k] at hlt'
        omega
      · intro hdisj
        have hm : (7 * k + 1) % 7 = 1 := by omega
        rw [hm] at hdisj
        norm_num at hdisj
    · constructor
      · intro hlt
        exfalso
        have hlt' := hlt (7 * k) (by omega)
        rw [hf0 k, hf2 k] at hlt'
        omega
      · intro hdisj
        have hm : (7 * k + 2) % 7 = 2 := by omega
        rw [hm] at hdisj
        norm_num at hdisj
    · constructor
      · intro _
        exact Or.inr (Or.inl (by omega))
      · intro _ l hl
        rw [hf3 k]
        rcases eq_or_ne l (7 * k + 2) with rfl | hprev
        · rw [hf2 k]
          omega
        · have hle := hf_le l
          have hl2 : l ≤ 7 * k + 1 := by omega
          have hlz : (l : ℤ) ≤ 7 * (k : ℤ) + 1 := by exact_mod_cast hl2
          omega
    · constructor
      · intro _
        exact Or.inr (Or.inr (by omega))
      · intro _ l hl
        rw [hf4 k]
        rcases eq_or_ne l (7 * k + 3) with rfl | hprev
        · rw [hf3 k]
          omega
        · have hle := hf_le l
          have hl2 : l ≤ 7 * k + 2 := by omega
          have hlz : (l : ℤ) ≤ 7 * (k : ℤ) + 2 := by exact_mod_cast hl2
          omega
    · constructor
      · intro hlt
        exfalso
        have hlt' := hlt (7 * k + 4) (by omega)
        rw [hf4 k, hf5 k] at hlt'
        omega
      · intro hdisj
        have hm : (7 * k + 5) % 7 = 5 := by omega
        rw [hm] at hdisj
        norm_num at hdisj
    · constructor
      · intro hlt
        exfalso
        have hlt' := hlt (7 * k + 3) (by omega)
        rw [hf3 k, hf6 k] at hlt'
        omega
      · intro hdisj
        have hm : (7 * k + 6) % 7 = 6 := by omega
        rw [hm] at hdisj
        norm_num at hdisj
  have hstep0 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 1) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) + 1 := by
    intro k
    rw [Nat.count_succ]
    simp [show (7 * k) % 7 = 0 by omega]
  have hstep1 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 2) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 1) := by
    intro k
    rw [show 7 * k + 2 = (7 * k + 1) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 1) % 7 = 1 by omega]
  have hstep2 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 2) := by
    intro k
    rw [show 7 * k + 3 = (7 * k + 2) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 2) % 7 = 2 by omega]
  have hstep3 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) + 1 := by
    intro k
    rw [show 7 * k + 4 = (7 * k + 3) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 3) % 7 = 3 by omega]
  have hstep4 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 5) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) + 1 := by
    intro k
    rw [show 7 * k + 5 = (7 * k + 4) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 4) % 7 = 4 by omega]
  have hstep5 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 6) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 5) := by
    intro k
    rw [show 7 * k + 6 = (7 * k + 5) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 5) % 7 = 5 by omega]
  have hstep6 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 7) =
      Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 6) := by
    intro k
    rw [show 7 * k + 7 = (7 * k + 6) + 1 by ring, Nat.count_succ]
    simp [show (7 * k + 6) % 7 = 6 by omega]
  have hcount0 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 7 * (k + 1) = 7 * k + 7 by ring, hstep6 k, hstep5 k, hstep4 k,
        hstep3 k, hstep2 k, hstep1 k, hstep0 k, ih]
      ring
  have hcount3 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) = 3 * k + 1 := by
    intro k
    rw [hstep2 k, hstep1 k, hstep0 k, hcount0 k]
  have hcount4 : ∀ k : ℕ, Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) = 3 * k + 2 := by
    intro k
    rw [hstep3 k, hcount3 k] <;> ring
  have hA : ∀ n : ℕ, A047327.P5576792846900131779.a n =
      if n % 3 = 0 then 7 * ((n / 3 : ℕ) : ℤ) + 3
      else if n % 3 = 1 then 7 * ((n / 3 : ℕ) : ℤ) + 5
      else 7 * ((n / 3 : ℕ) : ℤ) + 6 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;>
          simp [A047327.P5576792846900131779.a, SequenceMachineLib.rec_of_lt]
      · have hnge : 4 ≤ n := by omega
        have hlen : ([3, 5, 6, 10] : List ℤ).length ≤ n := by
          have h4 : ([3, 5, 6, 10] : List ℤ).length = 4 := rfl
          omega
        have hrec : A047327.P5576792846900131779.a n =
            A047327.P5576792846900131779.a (n - 1) +
            A047327.P5576792846900131779.a (n - 3) -
            A047327.P5576792846900131779.a (n - 4) := by
          simp only [A047327.P5576792846900131779.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
            if_pos (show n - 4 < n by omega)]
        rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        obtain ⟨k, s, hs, rfl⟩ : ∃ k s, s < 3 ∧ n = 3 * k + s :=
          ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
        interval_cases s
        · have hk2 : 2 ≤ k := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have hc2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          simp only [add_zero]
          rw [show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega,
            show (3 * k - 1) % 3 = 2 by omega, show (3 * k - 1) / 3 = k - 1 by omega,
            show (3 * k - 3) % 3 = 0 by omega, show (3 * k - 3) / 3 = k - 1 by omega,
            show (3 * k - 4) % 3 = 2 by omega, show (3 * k - 4) / 3 = k - 2 by omega,
            hc1, hc2]
          norm_num <;> ring
        · have hk1 : 1 ≤ k := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
            show (3 * k + 1 - 1) % 3 = 0 by omega, show (3 * k + 1 - 1) / 3 = k by omega,
            show (3 * k + 1 - 3) % 3 = 1 by omega, show (3 * k + 1 - 3) / 3 = k - 1 by omega,
            show (3 * k + 1 - 4) % 3 = 0 by omega, show (3 * k + 1 - 4) / 3 = k - 1 by omega,
            hc1]
          norm_num <;> ring
        · have hk1 : 1 ≤ k := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega,
            show (3 * k + 2 - 1) % 3 = 1 by omega, show (3 * k + 2 - 1) / 3 = k by omega,
            show (3 * k + 2 - 3) % 3 = 2 by omega, show (3 * k + 2 - 3) / 3 = k - 1 by omega,
            show (3 * k + 2 - 4) % 3 = 1 by omega, show (3 * k + 2 - 4) / 3 = k - 1 by omega,
            hc1]
          norm_num <;> ring
  have hA0 : ∀ k : ℕ, A047327.P5576792846900131779.a (3 * k) = 7 * (k : ℤ) + 3 := by
    intro k
    rw [hA (3 * k), show (3 * k) % 3 = 0 by omega, show (3 * k) / 3 = k by omega]
    norm_num <;> ring
  have hA1 : ∀ k : ℕ, A047327.P5576792846900131779.a (3 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    rw [hA (3 * k + 1), show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega]
    norm_num <;> ring
  have hA2 : ∀ k : ℕ, A047327.P5576792846900131779.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    rw [hA (3 * k + 2), show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega]
    norm_num <;> ring
  obtain ⟨k, s, hs, rfl⟩ : ∃ k s, s < 3 ∧ n = 3 * k + s :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases s
  · simp only [add_zero]
    have hnth : Nat.nth (fun j => ∀ l < j, P6466478027400676196.f1 l < P6466478027400676196.f1 j) (3 * k) = 7 * k := by
      simp only [hP]
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k)) = 7 * k :=
        Nat.nth_count (show (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k) from
          Or.inl (by omega))
      rw [hcount0 k] at h
      exact h
    simp only [P6466478027400676196.a, SequenceMachineLib.memo_apply, A047327,
      Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf0 k, hA0 k]
  · have hnth : Nat.nth (fun j => ∀ l < j, P6466478027400676196.f1 l < P6466478027400676196.f1 j) (3 * k + 1) = 7 * k + 3 := by
      simp only [hP]
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3)) = 7 * k + 3 :=
        Nat.nth_count (show (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 3) from
          Or.inr (Or.inl (by omega)))
      rw [hcount3 k] at h
      exact h
    simp only [P6466478027400676196.a, SequenceMachineLib.memo_apply, A047327,
      Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf3 k, hA1 k]
  · have hnth : Nat.nth (fun j => ∀ l < j, P6466478027400676196.f1 l < P6466478027400676196.f1 j) (3 * k + 2) = 7 * k + 4 := by
      simp only [hP]
      have h : Nat.nth (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
          (Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4)) = 7 * k + 4 :=
        Nat.nth_count (show (fun j => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * k + 4) from
          Or.inr (Or.inr (by omega)))
      rw [hcount4 k] at h
      exact h
    simp only [P6466478027400676196.a, SequenceMachineLib.memo_apply, A047327,
      Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
    rw [hnth, hf4 k, hA2 k]

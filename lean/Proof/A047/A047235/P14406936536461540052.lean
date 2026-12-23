import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, 2*n)]-2` -/
theorem A047235.P14406936536461540052.correct : A047235.P14406936536461540052.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P14406936536461540052.f1 (2 * k) = 4 := by
    intro k
    simp only [P14406936536461540052.f1, SequenceMachineLib.memo_apply]
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left 4 (2 * (2 * k))
    · exact Nat.dvd_gcd (by norm_num) ⟨k, by ring⟩
  have hf_odd : ∀ k : ℕ, P14406936536461540052.f1 (2 * k + 1) = 2 := by
    intro k
    simp only [P14406936536461540052.f1, SequenceMachineLib.memo_apply]
    have e : 2 * (2 * k + 1) = 4 * k + 2 := by ring
    have e2 : (4 * k + 2) % 4 = 2 := by omega
    rw [e, Nat.gcd_rec, e2]
    decide
  have hstepL : ∀ m : ℕ, P14406936536461540052.a (m + 1) =
      P14406936536461540052.a m + (P14406936536461540052.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P14406936536461540052.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P14406936536461540052.a 0 = 2 := by
    simp only [P14406936536461540052.a, P14406936536461540052.f1,
      SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ]
  have hL : ∀ k : ℕ, P14406936536461540052.a (2 * k) = 6 * (k : ℤ) + 2 ∧
      P14406936536461540052.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · show P14406936536461540052.a 0 = 6 * ((0 : ℕ) : ℤ) + 2
        rw [ha0]
        norm_num
      · have h1 : P14406936536461540052.f1 1 = 2 := by
          have h := hf_odd 0
          simpa using h
        have ha1 : P14406936536461540052.a 1 = 4 := by
          have hs := hstepL 0
          simp only [Nat.zero_add] at hs
          rw [ha0, h1] at hs
          rw [hs]
          norm_num
        show P14406936536461540052.a 1 = 6 * ((0 : ℕ) : ℤ) + 4
        rw [ha1]
        norm_num
    | succ k ih =>
      have hfirst : P14406936536461540052.a (2 * (k + 1)) =
          6 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have hf4 : (P14406936536461540052.f1 ((2 * k + 1) + 1) : ℤ) = 4 := by
          rw [← e]
          exact_mod_cast hf_even (k + 1)
        rw [e, hstepL (2 * k + 1), ih.2, hf4]
        push_cast
        ring
      refine ⟨hfirst, ?_⟩
      have e2 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
      have hf2 : (P14406936536461540052.f1 (2 * (k + 1) + 1) : ℤ) = 2 := by
        exact_mod_cast hf_odd (k + 1)
      rw [e2, hstepL (2 * (k + 1)), hfirst, hf2]
      push_cast
      ring
  have hb0 : A047235.P5560758299185322021.a 0 = 2 := by
    show SequenceMachineLib.rec [2] (fun n a => (6 * (n : ℤ)) - a (n - 1)) 0 = 2
    rw [SequenceMachineLib.rec_of_lt [2] (fun n a => (6 * (n : ℤ)) - a (n - 1)) (by decide)]
    simp
  have hb_succ : ∀ m : ℕ, A047235.P5560758299185322021.a (m + 1) =
      6 * ((m + 1 : ℕ) : ℤ) - A047235.P5560758299185322021.a m := by
    intro m
    show SequenceMachineLib.rec [2] (fun n a => (6 * (n : ℤ)) - a (n - 1)) (m + 1) =
      6 * ((m + 1 : ℕ) : ℤ) -
        SequenceMachineLib.rec [2] (fun n a => (6 * (n : ℤ)) - a (n - 1)) m
    rw [SequenceMachineLib.rec_of_le [2] (fun n a => (6 * (n : ℤ)) - a (n - 1))
      (Nat.le_add_left 1 m)]
    simp
  have hR : ∀ k : ℕ, A047235.P5560758299185322021.a (2 * k) =
        6 * (k : ℤ) + 2 ∧
      A047235.P5560758299185322021.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · show A047235.P5560758299185322021.a 0 = 6 * ((0 : ℕ) : ℤ) + 2
        rw [hb0]
        norm_num
      · show A047235.P5560758299185322021.a 1 = 6 * ((0 : ℕ) : ℤ) + 4
        have hs := hb_succ 0
        simp only [Nat.zero_add] at hs
        rw [hb0] at hs
        rw [hs]
        norm_num
    | succ k ih =>
      have hfirst : A047235.P5560758299185322021.a (2 * (k + 1)) =
          6 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, hb_succ (2 * k + 1), ih.2]
        push_cast
        ring
      refine ⟨hfirst, ?_⟩
      have e2 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by ring
      rw [e2, hb_succ (2 * (k + 1)), hfirst]
      push_cast
      ring
  have key : ∀ m : ℕ, P14406936536461540052.a m =
      A047235.P5560758299185322021.a m := by
    intro m
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m = 2 * k := by omega
      rw [hm, (hL k).1, (hR k).1]
    · rw [hk, (hL k).2, (hR k).2]
  rw [key n]
  simp only [A047235]
  rw [Nat.add_sub_cancel]

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `1-or(1, -(3*n))` -/
theorem A047233.P13313490708377987286.correct : A047233.P13313490708377987286.Spec := by
  intro n
  have hb0 : A047233.P16963656262737619274.a 0 = 0 := by
    have hlt0 : (0 : ℕ) < List.length [(0 : ℤ)] := by decide
    simp only [A047233.P16963656262737619274.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt0]
    simp
  have hstep : ∀ m : ℕ, A047233.P16963656262737619274.a (m + 1) =
      6 * ((m : ℤ) + 2) - A047233.P16963656262737619274.a m - 8 := by
    intro m
    have hlen : List.length [(0 : ℤ)] ≤ m + 1 := by
      show 1 ≤ m + 1
      omega
    simp only [A047233.P16963656262737619274.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have hlt : m < m + 1 := by omega
    simp [Nat.add_sub_cancel, hlt] <;> push_cast <;> ring
  have hbpair : ∀ k : ℕ, A047233.P16963656262737619274.a (2 * k) =
        6 * (k : ℤ) ∧
      A047233.P16963656262737619274.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have h := hstep 0
        rw [hb0] at h
        simpa using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h1 : A047233.P16963656262737619274.a (2 * (k + 1)) =
          6 * (((k + 1 : ℕ) : ℤ)) := by
        have eidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [eidx, hstep (2 * k + 1), ih2]
        push_cast
        ring
      have h2 : A047233.P16963656262737619274.a (2 * (k + 1) + 1) =
          6 * (((k + 1 : ℕ) : ℤ)) + 4 := by
        rw [hstep (2 * (k + 1)), h1]
        push_cast
        ring
      exact ⟨h1, h2⟩
  have hldiff_even : ∀ m : ℕ, Nat.ldiff (2 * m) 1 = 2 * m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero =>
      have hm : (2 * m) % 2 = 0 := by omega
      have hone : (1 : ℕ).testBit 0 = true := by simp [Nat.testBit_zero]
      rw [hone]
      simp [Nat.testBit_zero, hm]
    | succ i =>
      have hone : (1 : ℕ).testBit (i + 1) = false := by
        simp [Nat.testBit_succ]
      rw [hone]
      simp
  have hldiff_odd : ∀ m : ℕ, Nat.ldiff (2 * m + 1) 1 = 2 * m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero =>
      have hm1 : (2 * m + 1) % 2 = 1 := by omega
      have hm0 : (2 * m) % 2 = 0 := by omega
      have hone : (1 : ℕ).testBit 0 = true := by simp [Nat.testBit_zero]
      rw [hone]
      simp [Nat.testBit_zero, hm1, hm0]
    | succ i =>
      have hone : (1 : ℕ).testBit (i + 1) = false := by
        simp [Nat.testBit_succ]
      have hd1 : (2 * m + 1) / 2 = m := by omega
      have hd2 : (2 * m) / 2 = m := by omega
      rw [hone]
      simp [Nat.testBit_succ, hd1, hd2]
  have hlor_odd_nat : ∀ t : ℕ,
      Int.lor 1 (-(((2 * t + 1 : ℕ) : ℤ))) = -(((2 * t + 1 : ℕ) : ℤ)) := by
    intro t
    have e1 : (1 : ℤ) = Int.ofNat 1 := rfl
    have e2 : (-(((2 * t + 1 : ℕ) : ℤ))) = Int.negSucc (2 * t) := rfl
    rw [e1, e2]
    show Int.negSucc (Nat.ldiff (2 * t) 1) = Int.negSucc (2 * t)
    rw [hldiff_even t]
  have hlor_even_nat : ∀ t : ℕ,
      Int.lor 1 (-(((2 * t + 2 : ℕ) : ℤ))) = 1 - (((2 * t + 2 : ℕ) : ℤ)) := by
    intro t
    have e1 : (1 : ℤ) = Int.ofNat 1 := rfl
    have e2 : (-(((2 * t + 2 : ℕ) : ℤ))) = Int.negSucc (2 * t + 1) := rfl
    rw [e1, e2]
    show Int.negSucc (Nat.ldiff (2 * t + 1) 1) = 1 - (((2 * t + 2 : ℕ) : ℤ))
    rw [hldiff_odd t]
    have e3 : Int.negSucc (2 * t) = -(((2 * t + 1 : ℕ) : ℤ)) := rfl
    rw [e3]
    push_cast
    ring
  have hrhs : A047233 (n + 1) =
      A047233.P16963656262737619274.a n := by
    simp only [A047233, Nat.add_sub_cancel]
  simp only [P13313490708377987286.a, SequenceMachineLib.memo_apply]
  rw [hrhs]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero =>
      simp at hk
      subst hk
      rw [hb0]
      first | rfl | decide | norm_num [Int.lor]
    | succ k =>
      have hb_n : A047233.P16963656262737619274.a n =
          6 * (((k + 1 : ℕ) : ℤ)) := by
        have h := (hbpair (k + 1)).1
        have eidx : 2 * (k + 1) = n := by
          rw [hk]
          ring
        rw [eidx] at h
        exact h
      rw [hb_n]
      have earg : -(3 * (n : ℤ)) = -(((2 * (3 * k + 2) + 2 : ℕ) : ℤ)) := by
        rw [hk]
        push_cast
        ring
      rw [earg, hlor_even_nat (3 * k + 2)]
      push_cast
      ring
  · have hb_n : A047233.P16963656262737619274.a n = 6 * (k : ℤ) + 4 := by
      have h := (hbpair k).2
      rw [← hk] at h
      exact h
    rw [hb_n]
    have earg : -(3 * (n : ℤ)) = -(((2 * (3 * k + 1) + 1 : ℕ) : ℤ)) := by
      rw [hk]
      push_cast
      ring
    rw [earg, hlor_odd_nat (3 * k + 1)]
    push_cast
    ring

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[4*n-ceil(xor(1, n)/2)]` -/
theorem A047373.P14877128438902009145.correct : A047373.P14877128438902009145.Spec := by
  intro n
  classical
  have hx_even : ∀ m : ℕ, Nat.xor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have e1 : Nat.testBit 1 0 = true := rfl
      have e2 : Nat.testBit (2 * m) 0 = false := by simp [Nat.testBit_zero] <;> omega
      have e3 : Nat.testBit (2 * m + 1) 0 = true := by simp [Nat.testBit_zero] <;> omega
      simp [Nat.testBit_xor, e1, e2, e3] <;> omega
    | succ i =>
      have e1 : Nat.testBit 1 (i + 1) = false := by simp [Nat.testBit_succ]
      have e2 : Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ]
        congr 1
        omega
      have e3 : Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ]
        congr 1
        omega
      simp [Nat.testBit_xor, e1, e2, e3]
  have hx_odd : ∀ m : ℕ, Nat.xor 1 (2 * m + 1) = 2 * m := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have e1 : Nat.testBit 1 0 = true := rfl
      have e2 : Nat.testBit (2 * m + 1) 0 = true := by simp [Nat.testBit_zero] <;> omega
      have e3 : Nat.testBit (2 * m) 0 = false := by simp [Nat.testBit_zero] <;> omega
      simp [Nat.testBit_xor, e1, e2, e3] <;> omega
    | succ i =>
      have e1 : Nat.testBit 1 (i + 1) = false := by simp [Nat.testBit_succ]
      have e2 : Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ]
        congr 1
        omega
      have e3 : Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
        rw [Nat.testBit_succ]
        congr 1
        omega
      simp [Nat.testBit_xor, e1, e2, e3]
  have hf_even : ∀ m : ℕ, P14877128438902009145.f1 (2 * m) = 7 * (m : ℤ) - 1 := by
    intro m
    have hceil : ⌈(((2 * m + 1 : ℕ) : ℚ) / 2)⌉ = (m : ℤ) + 1 := by
      have hval : (((2 * m + 1 : ℕ) : ℚ) / 2) = (m : ℚ) + 1 / 2 := by
        push_cast
        ring
      rw [hval, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P14877128438902009145.f1, SequenceMachineLib.memo_apply, hx_even, hceil]
    push_cast
    ring
  have hf_odd : ∀ m : ℕ, P14877128438902009145.f1 (2 * m + 1) = 7 * (m : ℤ) + 4 := by
    intro m
    have hceil : ⌈(((2 * m : ℕ) : ℚ) / 2)⌉ = (m : ℤ) := by
      have hval : (((2 * m : ℕ) : ℚ) / 2) = (m : ℚ) := by
        push_cast
        ring
      rw [hval, Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [P14877128438902009145.f1, SequenceMachineLib.memo_apply, hx_odd, hceil]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ,
      (∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hf_odd]
        have hxx : x = 7 * (x / 7) + 4 := by omega
        omega
      · intro hmod
        apply hx (2 * ((x / 7) + 1))
        rw [hf_even]
        have hxx : x = 7 * (x / 7) + 6 := by omega
        omega
    · intro hx j hj
      have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hpar with hj2 | hj2
      · have hje : j = 2 * (j / 2) := by omega
        rw [hje, hf_even] at hj
        have h6 : x % 7 = 6 := by omega
        exact hx.2 h6
      · have hjo : j = 2 * (j / 2) + 1 := by omega
        rw [hjo, hf_odd] at hj
        have h4 : x % 7 = 4 := by omega
        exact hx.1 h4
  have hb0 : P12421009453321775014.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show (0 : ℕ) < [0, 1, 2, 3, 5].length by norm_num)
    first
      | exact h
      | simpa [P12421009453321775014.a] using h
  have hb1 : P12421009453321775014.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show (1 : ℕ) < [0, 1, 2, 3, 5].length by norm_num)
    first
      | exact h
      | simpa [P12421009453321775014.a] using h
  have hb2 : P12421009453321775014.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show (2 : ℕ) < [0, 1, 2, 3, 5].length by norm_num)
    first
      | exact h
      | simpa [P12421009453321775014.a] using h
  have hb3 : P12421009453321775014.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show (3 : ℕ) < [0, 1, 2, 3, 5].length by norm_num)
    first
      | exact h
      | simpa [P12421009453321775014.a] using h
  have hb4 : P12421009453321775014.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show (4 : ℕ) < [0, 1, 2, 3, 5].length by norm_num)
    first
      | exact h
      | simpa [P12421009453321775014.a] using h
  have hb_step : ∀ k : ℕ, P12421009453321775014.a (k + 5) = P12421009453321775014.a k + 7 := by
    intro k
    have h := SequenceMachineLib.rec_of_le [0, 1, 2, 3, 5]
      (fun n a => a (n - 5) + 7) (show [0, 1, 2, 3, 5].length ≤ k + 5 by simp)
    simpa [P12421009453321775014.a] using h
  have hcs : ∀ (q : ℕ → Prop) [DecidablePred q] (k : ℕ),
      Nat.count q (k + 1) = Nat.count q k + (if q k then 1 else 0) := by
    intro q _ k
    first
      | exact Nat.count_succ q k
      | (by_cases hk : q k <;> simp [Nat.count_eq_card_filter_range, Finset.range_succ, hk])
  have hcount_congr : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)) m =
        Nat.count (fun x : ℕ => x % 7 ≠ 4 ∧ x % 7 ≠ 6) m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [hcs, hcs, ih]
      by_cases hk : (∀ j, P14877128438902009145.f1 j ≠ (k : ℤ))
      · have hk2 := (hp_iff k).mp hk
        simp [hk, hk2]
      · have hk2 : ¬ (k % 7 ≠ 4 ∧ k % 7 ≠ 6) := by
          intro hcon
          exact hk ((hp_iff k).mpr hcon)
        simp [hk, hk2]
  have hcount7 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)) (m + 7) =
        Nat.count (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)) m + 5 := by
    intro m
    rw [hcount_congr (m + 7), hcount_congr m]
    have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
      omega
    rcases hm with h | h | h | h | h | h | h <;>
      rw [show m + 7 = (m + 6) + 1 by ring, hcs,
        show m + 6 = (m + 5) + 1 by ring, hcs,
        show m + 5 = (m + 4) + 1 by ring, hcs,
        show m + 4 = (m + 3) + 1 by ring, hcs,
        show m + 3 = (m + 2) + 1 by ring, hcs,
        show m + 2 = (m + 1) + 1 by ring, hcs, hcs] <;>
      simp [Nat.add_mod, h] <;>
      omega
  have hb_p : ∀ k : ℕ,
      ∀ j, P14877128438902009145.f1 j ≠ ((P12421009453321775014.a k : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp only [hb0, hb1, hb2, hb3, hb4] <;> rw [hp_iff] <;> norm_num
      · obtain ⟨t, ht⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
        have htlt : t < k := by omega
        have ht2 := (hp_iff (P12421009453321775014.a t)).mp (ih t htlt)
        rw [ht, hb_step, hp_iff]
        constructor <;> omega
  have hb_count : ∀ k : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ))
        (P12421009453321775014.a k) = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 5
      · interval_cases k <;> simp only [hb0, hb1, hb2, hb3, hb4] <;> rw [hcount_congr] <;> decide
      · obtain ⟨t, ht⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
        have htlt : t < k := by omega
        rw [ht, hb_step, hcount7, ih t htlt]
  have hinf : Set.Infinite {x : ℕ | ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)} := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    show ∀ j, P14877128438902009145.f1 j ≠ (((7 * (a + 1) : ℕ)) : ℤ)
    rw [hp_iff]
    constructor <;> omega
  first
    | haveI : Infinite {x : ℕ // ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ)} := hinf.to_subtype
    | skip
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ))
      (Nat.count (fun x : ℕ => ∀ j, P14877128438902009145.f1 j ≠ (x : ℤ))
        (P12421009453321775014.a n)) = P12421009453321775014.a n := by
    first
      | exact Nat.nth_count_of_infinite hinf (hb_p n)
      | exact Nat.nth_count hinf (hb_p n)
      | exact Nat.nth_count_of_infinite (hb_p n)
      | exact Nat.nth_count (hb_p n)
  rw [hb_count n] at hnth
  have hA : A047373 (n + 1) = ((P12421009453321775014.a n : ℕ) : ℤ) := rfl
  simp only [P14877128438902009145.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth, hA]

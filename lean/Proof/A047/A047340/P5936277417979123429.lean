import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(4, (n-1)%3)]]` -/
theorem A047340.P5936277417979123429.correct : A047340.P5936277417979123429.Spec := by
  classical
  have hf2_0 : P5936277417979123429.f2 0 = 1 := by
    show Int.gcd 4 (Int.tmod (((0 : ℕ) : ℤ) - 1) 3) = 1
    decide
  have hf2_1 : ∀ k : ℕ, P5936277417979123429.f2 (3 * k + 1) = 4 := by
    intro k
    have e : (((3 * k + 1 : ℕ) : ℤ) - 1) = ((3 * k : ℕ) : ℤ) := by
      push_cast
      ring
    have ht : Int.tmod ((3 * k : ℕ) : ℤ) 3 = 0 := by
      first
      | omega
      | simp
      | norm_num
    show Int.gcd 4 (Int.tmod ((((3 * k + 1 : ℕ) : ℤ)) - 1) 3) = 4
    rw [e, ht]
    decide
  have hf2_2 : ∀ k : ℕ, P5936277417979123429.f2 (3 * k + 2) = 1 := by
    intro k
    have e : (((3 * k + 2 : ℕ) : ℤ) - 1) = ((3 * k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    have ht : Int.tmod ((3 * k + 1 : ℕ) : ℤ) 3 = 1 := by
      first
      | omega
      | (rw [Int.tmod_eq_emod_of_nonneg (by positivity) (by norm_num)]; omega)
      | (rw [Int.tmod_eq_emod_of_nonneg (by positivity)]; omega)
      | (rw [Int.tmod_eq_emod_of_nonneg (by norm_num)]; omega)
      | (rw [← Int.emod_eq_tmod_of_nonneg (by positivity) (by norm_num)]; omega)
      | (rw [← Int.emod_eq_tmod_of_nonneg (by positivity)]; omega)
      | (simp only [Int.tmod_eq_emod_of_nonneg]; omega)
      | (simp only [← Int.emod_eq_tmod_of_nonneg]; omega)
      | (simp only [← Int.natCast_tmod]; omega)
      | (simp only [← Int.ofNat_tmod]; omega)
      | (simp only [← Nat.cast_ofNat, ← Int.natCast_tmod]; omega)
      | (simp only [← Nat.cast_ofNat, ← Int.ofNat_tmod]; omega)
      | (simp; omega)
    show Int.gcd 4 (Int.tmod ((((3 * k + 2 : ℕ) : ℤ)) - 1) 3) = 1
    rw [e, ht]
    decide
  have hf2_3 : ∀ k : ℕ, P5936277417979123429.f2 (3 * k + 3) = 2 := by
    intro k
    have e : (((3 * k + 3 : ℕ) : ℤ) - 1) = ((3 * k + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have ht : Int.tmod ((3 * k + 2 : ℕ) : ℤ) 3 = 2 := by
      first
      | omega
      | (rw [Int.tmod_eq_emod_of_nonneg (by positivity) (by norm_num)]; omega)
      | (rw [Int.tmod_eq_emod_of_nonneg (by positivity)]; omega)
      | (rw [Int.tmod_eq_emod_of_nonneg (by norm_num)]; omega)
      | (rw [← Int.emod_eq_tmod_of_nonneg (by positivity) (by norm_num)]; omega)
      | (rw [← Int.emod_eq_tmod_of_nonneg (by positivity)]; omega)
      | (simp only [Int.tmod_eq_emod_of_nonneg]; omega)
      | (simp only [← Int.emod_eq_tmod_of_nonneg]; omega)
      | (simp only [← Int.natCast_tmod]; omega)
      | (simp only [← Int.ofNat_tmod]; omega)
      | (simp only [← Nat.cast_ofNat, ← Int.natCast_tmod]; omega)
      | (simp only [← Nat.cast_ofNat, ← Int.ofNat_tmod]; omega)
      | (simp; omega)
    show Int.gcd 4 (Int.tmod ((((3 * k + 3 : ℕ) : ℤ)) - 1) 3) = 2
    rw [e, ht]
    decide
  have hf1_succ : ∀ n : ℕ, P5936277417979123429.f1 (n + 1) =
      P5936277417979123429.f1 n + P5936277417979123429.f2 (n + 1) := by
    intro n
    simp only [P5936277417979123429.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
  have hf10 : P5936277417979123429.f1 0 = 1 := by
    simp only [P5936277417979123429.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_one]
    exact hf2_0
  have hf21 : P5936277417979123429.f2 1 = 4 := by
    simpa using hf2_1 0
  have hf11 : P5936277417979123429.f1 1 = 5 := by
    simpa [hf10, hf21] using hf1_succ 0
  have hf22 : P5936277417979123429.f2 2 = 1 := by
    simpa using hf2_2 0
  have hf12 : P5936277417979123429.f1 2 = 6 := by
    simpa [hf11, hf22] using hf1_succ 1
  have hf1_all : ∀ k : ℕ, P5936277417979123429.f1 (3 * k) = 7 * k + 1 ∧
      P5936277417979123429.f1 (3 * k + 1) = 7 * k + 5 ∧
      P5936277417979123429.f1 (3 * k + 2) = 7 * k + 6 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using hf10, by simpa using hf11, by simpa using hf12⟩
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have s0 : P5936277417979123429.f1 (3 * (k + 1)) = 7 * (k + 1) + 1 := by
        have e1 : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
        have e2 : 3 * k + 2 + 1 = 3 * k + 3 := by ring
        rw [e1, hf1_succ, ih2, e2, hf2_3 k]
        ring
      have s1 : P5936277417979123429.f1 (3 * (k + 1) + 1) = 7 * (k + 1) + 5 := by
        rw [hf1_succ, s0, hf2_1 (k + 1)]
      have s2 : P5936277417979123429.f1 (3 * (k + 1) + 2) = 7 * (k + 1) + 6 := by
        have e : 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 := by ring
        rw [e, hf1_succ, s1, hf2_2 (k + 1)]
      exact ⟨s0, s1, s2⟩
  have hf1_0 : ∀ k : ℕ, P5936277417979123429.f1 (3 * k) = 7 * k + 1 :=
    fun k => (hf1_all k).1
  have hf1_1 : ∀ k : ℕ, P5936277417979123429.f1 (3 * k + 1) = 7 * k + 5 :=
    fun k => (hf1_all k).2.1
  have hf1_2 : ∀ k : ℕ, P5936277417979123429.f1 (3 * k + 2) = 7 * k + 6 :=
    fun k => (hf1_all k).2.2
  have hiff : ∀ x : ℕ, (∀ j, P5936277417979123429.f1 j ≠ x) ↔
      x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have hm : x % 7 = 1 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hm with hm | hm | hm
      · apply hx (3 * (x / 7))
        rw [hf1_0]
        omega
      · apply hx (3 * (x / 7) + 1)
        rw [hf1_1]
        omega
      · apply hx (3 * (x / 7) + 2)
        rw [hf1_2]
        omega
    · intro hx j hj
      have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with hj3 | hj3 | hj3
      · have hje : j = 3 * (j / 3) := by omega
        have hfx := hf1_0 (j / 3)
        rw [← hje] at hfx
        rw [hfx] at hj
        have hx7 : x % 7 = 1 := by omega
        omega
      · have hje : j = 3 * (j / 3) + 1 := by omega
        have hfx := hf1_1 (j / 3)
        rw [← hje] at hfx
        rw [hfx] at hj
        have hx7 : x % 7 = 5 := by omega
        omega
      · have hje : j = 3 * (j / 3) + 2 := by omega
        have hfx := hf1_2 (j / 3)
        rw [← hje] at hfx
        rw [hfx] at hj
        have hx7 : x % 7 = 6 := by omega
        omega
  have hcount7 : ∀ k : ℕ,
      Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k) = 4 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp0 : ∀ j, P5936277417979123429.f1 j ≠ 7 * k :=
        (hiff _).mpr (by omega)
      have hp1 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 1 := by
        intro h
        have hm := (hiff _).mp h
        omega
      have hp2 : ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 2 :=
        (hiff _).mpr (by omega)
      have hp3 : ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 3 :=
        (hiff _).mpr (by omega)
      have hp4 : ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 4 :=
        (hiff _).mpr (by omega)
      have hp5 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 5 := by
        intro h
        have hm := (hiff _).mp h
        omega
      have hp6 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * k + 6 := by
        intro h
        have hm := (hiff _).mp h
        omega
      have s0 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 1) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k) + 1 := by
        rw [Nat.count_succ, if_pos hp0]
      have s1 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 2) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 1) := by
        rw [show 7 * k + 2 = (7 * k + 1) + 1 by ring, Nat.count_succ, if_neg hp1]
        simp
      have s2 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 3) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 2) + 1 := by
        rw [show 7 * k + 3 = (7 * k + 2) + 1 by ring, Nat.count_succ, if_pos hp2]
      have s3 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 4) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 3) + 1 := by
        rw [show 7 * k + 4 = (7 * k + 3) + 1 by ring, Nat.count_succ, if_pos hp3]
      have s4 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 5) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 4) + 1 := by
        rw [show 7 * k + 5 = (7 * k + 4) + 1 by ring, Nat.count_succ, if_pos hp4]
      have s5 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 6) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 5) := by
        rw [show 7 * k + 6 = (7 * k + 5) + 1 by ring, Nat.count_succ, if_neg hp5]
        simp
      have s6 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 7) =
          Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * k + 6) := by
        rw [show 7 * k + 7 = (7 * k + 6) + 1 by ring, Nat.count_succ, if_neg hp6]
        simp
      have e : 7 * (k + 1) = 7 * k + 7 := by ring
      rw [e]
      omega
  have hB0 : A047340.P7029948353706989535.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([0, 2, 3, 4, 7] : List ℤ).length by decide)
    simpa [A047340.P7029948353706989535.a] using h
  have hB1 : A047340.P7029948353706989535.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([0, 2, 3, 4, 7] : List ℤ).length by decide)
    simpa [A047340.P7029948353706989535.a] using h
  have hB2 : A047340.P7029948353706989535.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([0, 2, 3, 4, 7] : List ℤ).length by decide)
    simpa [A047340.P7029948353706989535.a] using h
  have hB3 : A047340.P7029948353706989535.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([0, 2, 3, 4, 7] : List ℤ).length by decide)
    simpa [A047340.P7029948353706989535.a] using h
  have hB4 : A047340.P7029948353706989535.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([0, 2, 3, 4, 7] : List ℤ).length by decide)
    simpa [A047340.P7029948353706989535.a] using h
  have hBrec : ∀ n : ℕ, 5 ≤ n →
      A047340.P7029948353706989535.a n =
        A047340.P7029948353706989535.a (n - 1) +
          A047340.P7029948353706989535.a (n - 4) -
          A047340.P7029948353706989535.a (n - 5) := by
    intro n hn5
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (by simpa using hn5)
    simp only [A047340.P7029948353706989535.a]
    rw [h]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 4 < n by omega),
      if_pos (show n - 5 < n by omega)]
  have hBform : ∀ n : ℕ, A047340.P7029948353706989535.a n =
      7 * (((n / 4 : ℕ)) : ℤ) + (((n % 4 + (n % 4 + 3) / 4 : ℕ)) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hB0, hB1, hB2, hB3, hB4]
      · have hn5 : 5 ≤ n := by omega
        rw [hBrec n hn5, ih (n - 1) (by omega), ih (n - 4) (by omega),
          ih (n - 5) (by omega)]
        omega
  have hacand : ∀ n : ℕ, P5936277417979123429.a n =
      7 * (n / 4) + (n % 4 + (n % 4 + 3) / 4) := by
    intro n
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have key : ∀ m : ℕ, (∀ j, P5936277417979123429.f1 j ≠ m) →
        Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) m = n →
        P5936277417979123429.a n = m := by
      intro m hp hc
      have hnth := Nat.nth_count
        (p := fun x => ∀ j, P5936277417979123429.f1 j ≠ x) hp
      rw [hc] at hnth
      simp only [P5936277417979123429.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
    rcases hr with hr | hr | hr | hr
    · refine key _ ?_ ?_
      · exact (hiff _).mpr (by omega)
      · have e : 7 * (n / 4) + (n % 4 + (n % 4 + 3) / 4) = 7 * (n / 4) := by omega
        rw [e, hcount7]
        omega
    · refine key _ ?_ ?_
      · exact (hiff _).mpr (by omega)
      · have e : 7 * (n / 4) + (n % 4 + (n % 4 + 3) / 4) = 7 * (n / 4) + 2 := by omega
        have hp0 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) :=
          (hiff _).mpr (by omega)
        have hp1 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 1 := by
          intro h
          have hm := (hiff _).mp h
          omega
        have s0 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 1) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * (n / 4)) + 1 := by
          rw [Nat.count_succ, if_pos hp0]
        have s1 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 2) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 1) := by
          rw [show 7 * (n / 4) + 2 = (7 * (n / 4) + 1) + 1 by ring, Nat.count_succ,
            if_neg hp1]
          simp
        have h7 := hcount7 (n / 4)
        rw [e]
        omega
    · refine key _ ?_ ?_
      · exact (hiff _).mpr (by omega)
      · have e : 7 * (n / 4) + (n % 4 + (n % 4 + 3) / 4) = 7 * (n / 4) + 3 := by omega
        have hp0 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) :=
          (hiff _).mpr (by omega)
        have hp1 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 1 := by
          intro h
          have hm := (hiff _).mp h
          omega
        have hp2 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 2 :=
          (hiff _).mpr (by omega)
        have s0 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 1) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * (n / 4)) + 1 := by
          rw [Nat.count_succ, if_pos hp0]
        have s1 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 2) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 1) := by
          rw [show 7 * (n / 4) + 2 = (7 * (n / 4) + 1) + 1 by ring, Nat.count_succ,
            if_neg hp1]
          simp
        have s2 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 3) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 2) + 1 := by
          rw [show 7 * (n / 4) + 3 = (7 * (n / 4) + 2) + 1 by ring, Nat.count_succ,
            if_pos hp2]
        have h7 := hcount7 (n / 4)
        rw [e]
        omega
    · refine key _ ?_ ?_
      · exact (hiff _).mpr (by omega)
      · have e : 7 * (n / 4) + (n % 4 + (n % 4 + 3) / 4) = 7 * (n / 4) + 4 := by omega
        have hp0 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) :=
          (hiff _).mpr (by omega)
        have hp1 : ¬ ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 1 := by
          intro h
          have hm := (hiff _).mp h
          omega
        have hp2 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 2 :=
          (hiff _).mpr (by omega)
        have hp3 : ∀ j, P5936277417979123429.f1 j ≠ 7 * (n / 4) + 3 :=
          (hiff _).mpr (by omega)
        have s0 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 1) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x) (7 * (n / 4)) + 1 := by
          rw [Nat.count_succ, if_pos hp0]
        have s1 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 2) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 1) := by
          rw [show 7 * (n / 4) + 2 = (7 * (n / 4) + 1) + 1 by ring, Nat.count_succ,
            if_neg hp1]
          simp
        have s2 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 3) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 2) + 1 := by
          rw [show 7 * (n / 4) + 3 = (7 * (n / 4) + 2) + 1 by ring, Nat.count_succ,
            if_pos hp2]
        have s3 : Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
            (7 * (n / 4) + 4) =
            Nat.count (fun x => ∀ j, P5936277417979123429.f1 j ≠ x)
              (7 * (n / 4) + 3) + 1 := by
          rw [show 7 * (n / 4) + 4 = (7 * (n / 4) + 3) + 1 by ring, Nat.count_succ,
            if_pos hp3]
        have h7 := hcount7 (n / 4)
        rw [e]
        omega
  intro n
  have hroot : A047340 (n + 1) = A047340.P7029948353706989535.a n := by
    simp only [A047340, Nat.add_sub_cancel]
  rw [hroot, hBform n, hacand n]
  push_cast
  ring

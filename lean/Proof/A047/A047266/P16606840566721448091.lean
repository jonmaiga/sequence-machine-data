import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[floor(n/2)+or(2, n)]` -/
theorem A047266.P16606840566721448091.correct : A047266.P16606840566721448091.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 2 j = 4 * (j / 4) + (j % 2) + 2 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 2 j = 2 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (4 * (j / 4) + (j % 2) + 2) % 2 = j % 2 := by omega
      have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj with hj | hj <;> simp [Nat.testBit_zero, hm1, hj] <;> omega
    | succ i =>
      cases i with
      | zero =>
        have hd1 : (4 * (j / 4) + (j % 2) + 2) / 2 = 2 * (j / 4) + 1 := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := rfl
        have hm4 : (2 * (j / 4) + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_succ, hd1, hd3]
        simp [Nat.testBit_zero, hm4]
      | succ k =>
        have hd1 : (4 * (j / 4) + (j % 2) + 2) / 2 = 2 * (j / 4) + 1 := by omega
        have hd2 : (2 * (j / 4) + 1) / 2 = j / 4 := by omega
        have hd4 : (j / 2) / 2 = j / 4 := by omega
        have hd3 : (2 : ℕ) / 2 = 1 := rfl
        have hd6 : (1 : ℕ) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, hd1, hd2, hd4, hd3, hd6]
        simp
  have hfloor : ∀ j : ℕ, ⌊(j : ℚ) / 2⌋ = ↑(j / 2) := by
    intro j
    have h1 : (↑(j / 2) : ℚ) ≤ (j : ℚ) / 2 := by
      have hnat : 2 * (j / 2) ≤ j := by omega
      have hcast : (↑(2 * (j / 2)) : ℚ) ≤ (j : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have h2 : (j : ℚ) / 2 < (↑(j / 2) : ℚ) + 1 := by
      have hnat : j < 2 * (j / 2) + 2 := by omega
      have hcast : (j : ℚ) < (↑(2 * (j / 2) + 2) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨h1, h2⟩
  have hf1 : ∀ j : ℕ, P16606840566721448091.f1 j = ↑(j / 2 + Nat.lor 2 j) := by
    intro j
    simp only [P16606840566721448091.f1, SequenceMachineLib.memo_apply, hfloor j]
    exact (Nat.cast_add _ _).symm
  have hp_iff : ∀ x : ℕ, (∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hp
      by_cases h2 : x % 6 = 2
      · exfalso
        apply hp (4 * (x / 6))
        rw [hf1]
        have hn : (4 * (x / 6)) / 2 + Nat.lor 2 (4 * (x / 6)) = x := by
          rw [hlor]
          omega
        exact_mod_cast hn
      by_cases h3 : x % 6 = 3
      · exfalso
        apply hp (4 * (x / 6) + 1)
        rw [hf1]
        have hn : (4 * (x / 6) + 1) / 2 + Nat.lor 2 (4 * (x / 6) + 1) = x := by
          rw [hlor]
          omega
        exact_mod_cast hn
      by_cases h4 : x % 6 = 4
      · exfalso
        apply hp (4 * (x / 6) + 3)
        rw [hf1]
        have hn : (4 * (x / 6) + 3) / 2 + Nat.lor 2 (4 * (x / 6) + 3) = x := by
          rw [hlor]
          omega
        exact_mod_cast hn
      omega
    · intro hx j hEq
      have hn : j / 2 + Nat.lor 2 j = x := by
        rw [hf1] at hEq
        exact_mod_cast hEq
      rw [hlor] at hn
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) m =
        3 * (m / 6) + min (m % 6) 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 5
      · have hpm : ∀ j, P16606840566721448091.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P16606840566721448091.f1 j ≠ (m : ℤ) :=
          fun hp => hm ((hp_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hnth : ∀ n, Nat.nth (fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) n =
      6 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 5) := by
    intro n
    have key : ∀ C : ℕ, (∀ j, P16606840566721448091.f1 j ≠ (C : ℤ)) →
        Nat.count (fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) C = n →
        Nat.nth (fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) n = C := by
      intro C hpC hc
      have h := Nat.nth_count (p := fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) hpC
      rw [hc] at h
      exact h
    by_cases h0 : n % 3 = 0
    · have hC := key (6 * (n / 3))
        ((hp_iff _).mpr (show (6 * (n / 3)) % 6 = 0 ∨ (6 * (n / 3)) % 6 = 1 ∨
          (6 * (n / 3)) % 6 = 5 by omega))
        (by rw [hcount]; omega)
      rw [hC]
      simp [h0]
    by_cases h1 : n % 3 = 1
    · have hC := key (6 * (n / 3) + 1)
        ((hp_iff _).mpr (show (6 * (n / 3) + 1) % 6 = 0 ∨ (6 * (n / 3) + 1) % 6 = 1 ∨
          (6 * (n / 3) + 1) % 6 = 5 by omega))
        (by rw [hcount]; omega)
      rw [hC]
      simp [h0, h1]
    · have h2 : n % 3 = 2 := by omega
      have hC := key (6 * (n / 3) + 5)
        ((hp_iff _).mpr (show (6 * (n / 3) + 5) % 6 = 0 ∨ (6 * (n / 3) + 5) % 6 = 1 ∨
          (6 * (n / 3) + 5) % 6 = 5 by omega))
        (by rw [hcount]; omega)
      rw [hC]
      simp [h0, h1]
  have hrec : ∀ n, A047266.P2940400626504877787.a n =
      ↑(6 * (n / 3) + (if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 5)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn4 : n < 4
      · interval_cases n <;>
          simp [A047266.P2940400626504877787.a, SequenceMachineLib.rec_of_lt]
      · have hn : 4 ≤ n := by omega
        have hstep : A047266.P2940400626504877787.a n =
            A047266.P2940400626504877787.a (n - 1) +
            A047266.P2940400626504877787.a (n - 3) -
            A047266.P2940400626504877787.a (n - 4) := by
          have hle : ([0, 1, 5, 6] : List ℤ).length ≤ n := by simpa using hn
          have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
          show SequenceMachineLib.rec ([0, 1, 5, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
            SequenceMachineLib.rec ([0, 1, 5, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
            SequenceMachineLib.rec ([0, 1, 5, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
            SequenceMachineLib.rec ([0, 1, 5, 6] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
          rw [h]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
            if_pos (show n - 4 < n by omega)]
        rw [hstep, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hc | hc | hc
        · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega),
            if_neg (show ¬ ((n - 1) % 3 = 1) by omega),
            if_pos (show (n - 3) % 3 = 0 by omega),
            if_neg (show ¬ ((n - 4) % 3 = 0) by omega),
            if_neg (show ¬ ((n - 4) % 3 = 1) by omega), if_pos hc]
          omega
        · rw [if_pos (show (n - 1) % 3 = 0 by omega),
            if_neg (show ¬ ((n - 3) % 3 = 0) by omega),
            if_pos (show (n - 3) % 3 = 1 by omega),
            if_pos (show (n - 4) % 3 = 0 by omega),
            if_neg (show ¬ (n % 3 = 0) by omega), if_pos hc]
          omega
        · rw [if_neg (show ¬ ((n - 1) % 3 = 0) by omega),
            if_pos (show (n - 1) % 3 = 1 by omega),
            if_neg (show ¬ ((n - 3) % 3 = 0) by omega),
            if_neg (show ¬ ((n - 3) % 3 = 1) by omega),
            if_neg (show ¬ ((n - 4) % 3 = 0) by omega),
            if_pos (show (n - 4) % 3 = 1 by omega),
            if_neg (show ¬ (n % 3 = 0) by omega),
            if_neg (show ¬ (n % 3 = 1) by omega)]
          omega
  have ha_eq : ∀ k : ℕ, P16606840566721448091.a k =
      Nat.nth (fun x => ∀ j, P16606840566721448091.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P16606840566721448091.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hrhs : A047266 (n + 1) = A047266.P2940400626504877787.a n := by
    simp [A047266]
  rw [ha_eq n, hnth n, hrhs, hrec n]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)]+n` -/
theorem A047386.P3746608129867174181.correct : A047386.P3746608129867174181.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf1 : ∀ j : ℕ, P3746608129867174181.f1 j = 2 * (j + (1 - j % 2)) := by
    intro j
    simp only [P3746608129867174181.f1, SequenceMachineLib.memo_apply, hlor]
  have hp_iff : ∀ x : ℕ, (∀ j, P3746608129867174181.f1 j ≠ x) ↔ x % 4 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 2)
      rw [hf1]
      omega
    · intro hx j
      rw [hf1]
      intro heq
      apply hx
      omega
  have ha_eq : ∀ k : ℕ, P3746608129867174181.a k =
      Nat.nth (fun x => ∀ j, P3746608129867174181.f1 j ≠ x) k + k := by
    intro k
    simp only [P3746608129867174181.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P3746608129867174181.f1 j ≠ x) m = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 2
      · have hpm : ¬ ∀ j, P3746608129867174181.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P3746608129867174181.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth_all : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P3746608129867174181.f1 j ≠ x) k = k + (k + 1) / 3 := by
    intro k
    have hpC : ∀ j, P3746608129867174181.f1 j ≠ (k + (k + 1) / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P3746608129867174181.f1 j ≠ x)
        (k + (k + 1) / 3) = k := by
      rw [hcount]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P3746608129867174181.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have haF : ∀ k : ℕ, P3746608129867174181.a k = 2 * k + (k + 1) / 3 := by
    intro k
    rw [ha_eq k, hnth_all k]
    omega
  have Hb : ∀ k : ℕ, A047386.P2577178386288031813.a k =
      ((2 * k + (k + 1) / 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : k < 4
      · obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        · norm_num [A047386.P2577178386288031813.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047386.P2577178386288031813.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047386.P2577178386288031813.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047386.P2577178386288031813.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        have hrec : A047386.P2577178386288031813.a k =
            A047386.P2577178386288031813.a (k - 1) +
            A047386.P2577178386288031813.a (k - 3) -
            A047386.P2577178386288031813.a (k - 4) := by
          simp only [A047386.P2577178386288031813.a]
          rw [SequenceMachineLib.rec_of_le _ _ hk4]
          have hlt1 : k - 1 < k := by omega
          have hlt3 : k - 3 < k := by omega
          have hlt4 : k - 4 < k := by omega
          simp [hlt1, hlt3, hlt4]
        rw [hrec, IH (k - 1) (by omega), IH (k - 3) (by omega), IH (k - 4) (by omega)]
        have hnat : (2 * k + (k + 1) / 3) + (2 * (k - 4) + ((k - 4) + 1) / 3) =
            (2 * (k - 1) + ((k - 1) + 1) / 3) + (2 * (k - 3) + ((k - 3) + 1) / 3) := by
          omega
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
        simp only [Nat.cast_add] at hcast ⊢
        linarith
  have hrhs : A047386 (n + 1) = A047386.P2577178386288031813.a n := rfl
  rw [haF n, hrhs, Hb n]

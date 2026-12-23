import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(3, n)-1]+n` -/
theorem A047386.P1134559348680697058.correct : A047386.P1134559348680697058.Spec := by
  intro n
  classical
  have hlor3 : ∀ j : ℕ, Nat.lor 3 j = 4 * (j / 4) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 3 j = 3 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      have h0 : (4 * (j / 4) + 3) % 2 = 1 := by omega
      simp [Nat.testBit_zero, h0]
    | succ i =>
      cases i with
      | zero =>
        have h0 : ((4 * (j / 4) + 3) / 2) % 2 = 1 := by omega
        simp [Nat.testBit_succ, Nat.testBit_zero, h0]
      | succ i =>
        have hdiv1 : (4 * (j / 4) + 3) / 2 / 2 = j / 4 := by omega
        have hdiv2 : j / 2 / 2 = j / 4 := by omega
        simp only [Nat.testBit_succ, hdiv1, hdiv2]
        simp
  have hf1 : ∀ j : ℕ, P1134559348680697058.f1 j = (Nat.lor 3 j : ℤ) - 1 := by
    intro j
    simp only [P1134559348680697058.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P1134559348680697058.f1 j ≠ (x : ℤ)) ↔ x % 4 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1]
      have hxeq : Nat.lor 3 x = x + 1 := by
        rw [hlor3]
        omega
      rw [hxeq]
      push_cast
      omega
    · intro hx j hfj
      rw [hf1, hlor3] at hfj
      have hfj' : (x : ℤ) = 4 * ((j / 4 : ℕ) : ℤ) + 2 := by
        push_cast at hfj
        omega
      have hxeq : x = 4 * (j / 4) + 2 := by exact_mod_cast hfj'
      apply hx
      omega
  have ha_eq : ∀ k : ℕ, P1134559348680697058.a k =
      Nat.nth (fun x => ∀ j, P1134559348680697058.f1 j ≠ (x : ℤ)) k + k := by
    intro k
    simp only [P1134559348680697058.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P1134559348680697058.f1 j ≠ (x : ℤ)) m = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 2
      · have hpm : ¬ ∀ j, P1134559348680697058.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P1134559348680697058.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P1134559348680697058.f1 j ≠ ((n + (n + 1) / 3 : ℕ) : ℤ) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P1134559348680697058.f1 j ≠ (x : ℤ))
      (n + (n + 1) / 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P1134559348680697058.f1 j ≠ (x : ℤ)) n =
      n + (n + 1) / 3 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P1134559348680697058.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hBdef : ∀ k, A047386.P2577178386288031813.a k =
      SequenceMachineLib.rec ([0, 2, 5, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k := fun k => rfl
  have hB0 : A047386.P2577178386288031813.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    rw [hBdef 0, h]
    decide
  have hB1 : A047386.P2577178386288031813.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    rw [hBdef 1, h]
    decide
  have hB2 : A047386.P2577178386288031813.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    rw [hBdef 2, h]
    decide
  have hB3 : A047386.P2577178386288031813.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    rw [hBdef 3, h]
    decide
  have hB : ∀ k, A047386.P2577178386288031813.a k =
      2 * (k : ℤ) + (((k + 1) / 3 : ℕ) : ℤ) := by
    intro k0
    refine Nat.strong_induction_on k0 ?_
    intro k IH
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [hB0, hB1, hB2, hB3]
    · have hk4 : 4 ≤ k := by omega
      have hrec : A047386.P2577178386288031813.a k =
          A047386.P2577178386288031813.a (k - 1) +
          A047386.P2577178386288031813.a (k - 3) -
          A047386.P2577178386288031813.a (k - 4) := by
        have hlen : ([0, 2, 5, 7] : List ℤ).length ≤ k := by
          have hl : ([0, 2, 5, 7] : List ℤ).length = 4 := rfl
          omega
        rw [hBdef k, SequenceMachineLib.rec_of_le _ _ hlen]
        simp [show k - 1 < k by omega, show k - 3 < k by omega,
          show k - 4 < k by omega, ← hBdef]
      rw [hrec, IH (k - 1) (by omega), IH (k - 3) (by omega), IH (k - 4) (by omega)]
      omega
  have hrhs : A047386 (n + 1) =
      A047386.P2577178386288031813.a n := rfl
  rw [ha_eq n, hnth, hrhs, hB n]
  push_cast
  ring

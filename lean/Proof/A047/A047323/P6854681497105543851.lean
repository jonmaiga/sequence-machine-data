import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+3, (2*n+1)%7+n]` -/
theorem A047323.P6854681497105543851.correct : A047323.P6854681497105543851.Spec := by
  intro n
  have hp : ∀ j : ℕ, (j + 3 < (2 * j + 1) % 7 + j) ↔
      (j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6) := by
    intro j
    have hj : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
        j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
    rcases hj with h | h | h | h | h | h | h <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6) m =
      3 * (m / 7) + (if m % 7 ≤ 2 then 0 else if m % 7 ≤ 5 then 1 else
        if m % 7 = 6 then 2 else 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      split_ifs <;> omega
  have hnthE : ∀ k : ℕ, Nat.nth (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6) k =
      2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0) := by
    intro k
    have hpE : (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0)) := by
      show (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0)) % 7 = 2 ∨
        (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0)) % 7 = 5 ∨
        (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0)) % 7 = 6
      split_ifs <;> omega
    have hcountE : Nat.count (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0)) = k := by
      rw [hcount]
      split_ifs <;> omega
    have hnth : Nat.nth (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6)
        (Nat.count (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6)
          (2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0))) =
        2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0) :=
      Nat.nth_count hpE
    rw [hcountE] at hnth
    exact hnth
  have ha : ∀ k : ℕ, P6854681497105543851.a k =
      2 * k + 2 + k / 3 + (if k % 3 = 1 then 1 else 0) := by
    intro k
    have hfun : (fun j => P6854681497105543851.f1 j <
        P6854681497105543851.f2 j) =
        (fun j => j % 7 = 2 ∨ j % 7 = 5 ∨ j % 7 = 6) := by
      funext j
      apply propext
      simp only [P6854681497105543851.f1, P6854681497105543851.f2,
        SequenceMachineLib.memo_apply]
      exact hp j
    simp only [P6854681497105543851.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hfun]
    exact hnthE k
  have hb0 : P3537083881865610159.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P3537083881865610159.a] using h
  have hb1 : P3537083881865610159.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P3537083881865610159.a] using h
  have hb2 : P3537083881865610159.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P3537083881865610159.a] using h
  have hb3 : P3537083881865610159.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P3537083881865610159.a] using h
  have hB : ∀ k : ℕ, ((2 * k + 2 + k / 3 +
      (if k % 3 = 1 then 1 else 0) : ℕ) : ℤ) =
      P3537083881865610159.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3]
      · have hk4 : 4 ≤ k := by omega
        have hstep : P3537083881865610159.a k =
            P3537083881865610159.a (k - 1) + P3537083881865610159.a (k - 3) -
            P3537083881865610159.a (k - 4) := by
          have hlen : ([2, 5, 6, 9] : List ℤ).length ≤ k := by simpa using hk4
          have h := SequenceMachineLib.rec_of_le ([2, 5, 6, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp only [P3537083881865610159.a, SequenceMachineLib.memo_apply]
          rw [h]
          simp [show k - 1 < k by omega, show k - 3 < k by omega,
            show k - 4 < k by omega]
        rw [hstep, ← IH (k - 1) (by omega), ← IH (k - 3) (by omega),
          ← IH (k - 4) (by omega)]
        split_ifs <;> omega
  simp only [A047323, Nat.add_sub_cancel]
  rw [ha n]
  exact hB n

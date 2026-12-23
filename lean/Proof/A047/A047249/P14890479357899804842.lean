import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n+3)%6, 3%(n+1)]` -/
theorem A047249.P14890479357899804842.correct : A047249.P14890479357899804842.Spec := by
  have hp : ∀ j : ℕ, ((j + 3) % 6 < 3 % (j + 1)) ↔
        (j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5) := by
    intro j
    by_cases hj : j < 3
    · interval_cases j <;> decide
    · have hj3 : 3 ≤ j := by omega
      have h2 : 3 % (j + 1) = 3 := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      omega
  have hcount_form : ∀ m : ℕ,
      Nat.count (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j) m =
        3 * (m / 6) + (m % 6 - 3) := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m IH =>
      rw [Nat.count_succ, IH]
      split_ifs with hpm
      · have hpm2 : (m + 3) % 6 < 3 % (m + 1) := hpm
        have hm := (hp m).mp hpm2
        rcases hm with h | h | h <;> omega
      · have hm : ¬ (m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5) := by
          intro h
          exact hpm ((hp m).mpr h)
        push_neg at hm
        omega
  have hcountFn : ∀ k : ℕ,
      Nat.count (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j)
        (2 * k + 3 - k % 3) = k := by
    intro k
    rw [hcount_form]
    omega
  have hpFn : ∀ k : ℕ,
      (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j)
        (2 * k + 3 - k % 3) := by
    intro k
    simp only [P14890479357899804842.f1, P14890479357899804842.f2,
      SequenceMachineLib.memo_apply]
    apply (hp _).mpr
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
      omega
    rcases h3 with h | h | h <;>
      first | omega | (left; omega) | (right; left; omega) | (right; right; omega)
  have hnthFn : ∀ k : ℕ,
      Nat.nth (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j) k =
        2 * k + 3 - k % 3 := by
    intro k
    have h : Nat.nth (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j)
        (Nat.count (fun j => P14890479357899804842.f1 j < P14890479357899804842.f2 j)
          (2 * k + 3 - k % 3)) = 2 * k + 3 - k % 3 :=
      Nat.nth_count (hpFn k)
    simpa [hcountFn k] using h
  have hrec : ∀ k : ℕ, P13199548698468958868.a k = ((2 * k + 3 - k % 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · interval_cases k <;>
          simp only [P13199548698468958868.a, SequenceMachineLib.memo_apply] <;>
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> simp
      · have hk4 : 4 ≤ k := by omega
        have hstep : P13199548698468958868.a k =
            P13199548698468958868.a (k - 1) + P13199548698468958868.a (k - 3) -
              P13199548698468958868.a (k - 4) := by
          have hle : ([3, 4, 5, 9] : List ℤ).length ≤ k := by
            simp
            omega
          simp only [P13199548698468958868.a, SequenceMachineLib.memo_apply]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show k - 1 < k by omega, show k - 3 < k by omega,
            show k - 4 < k by omega]
        rw [hstep, IH (k - 1) (by omega), IH (k - 3) (by omega), IH (k - 4) (by omega)]
        omega
  intro n
  simp only [P14890479357899804842.a, A047249, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnthFn n, hrec n]

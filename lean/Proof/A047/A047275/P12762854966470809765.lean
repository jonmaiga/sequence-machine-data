import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(n+1)%7+n, n+3]` -/
theorem A047275.P12762854966470809765.correct : A047275.P12762854966470809765.Spec := by
  intro n
  have hpB : ∀ k, ((k + 4 * ((k + 1) / 3)) + 1) % 7 + (k + 4 * ((k + 1) / 3)) < (k + 4 * ((k + 1) / 3)) + 3 := by
    intro k
    omega
  have h7 : ∀ x, Nat.count (fun j => (j + 1) % 7 + j < j + 3) (x + 7) = Nat.count (fun j => (j + 1) % 7 + j < j + 3) x + 3 := by
    intro x
    have hs : ∀ y, Nat.count (fun j => (j + 1) % 7 + j < j + 3) (y + 1) = Nat.count (fun j => (j + 1) % 7 + j < j + 3) y + (if (y + 1) % 7 + y < y + 3 then 1 else 0) := by
      intro y
      exact Nat.count_succ _ y
    rw [show x + 7 = x + 6 + 1 by omega, hs, show x + 6 = x + 5 + 1 by omega, hs, show x + 5 = x + 4 + 1 by omega, hs, show x + 4 = x + 3 + 1 by omega, hs, show x + 3 = x + 2 + 1 by omega, hs, show x + 2 = x + 1 + 1 by omega, hs, hs]
    split_ifs <;> omega
  have hcount : ∀ k, Nat.count (fun j => (j + 1) % 7 + j < j + 3) (k + 4 * ((k + 1) / 3)) = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> decide
      · have hB : k + 4 * ((k + 1) / 3) = (k - 3) + 4 * (((k - 3) + 1) / 3) + 7 := by omega
        rw [hB, h7, ih (k - 3) (by omega)]
        omega
  have hnth : ∀ k, Nat.nth (fun j => (j + 1) % 7 + j < j + 3) k = k + 4 * ((k + 1) / 3) := by
    intro k
    have h := Nat.nth_count (p := fun j => (j + 1) % 7 + j < j + 3) (hpB k)
    rw [hcount k] at h
    exact h
  have hb0 : A047275.P5945346147382635457.a 0 = 0 := by
    simp only [A047275.P5945346147382635457.a]
    rw [SequenceMachineLib.rec_of_lt (n := 0) ([0, 1, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have hb1 : A047275.P5945346147382635457.a 1 = 1 := by
    simp only [A047275.P5945346147382635457.a]
    rw [SequenceMachineLib.rec_of_lt (n := 1) ([0, 1, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have hb2 : A047275.P5945346147382635457.a 2 = 6 := by
    simp only [A047275.P5945346147382635457.a]
    rw [SequenceMachineLib.rec_of_lt (n := 2) ([0, 1, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have hb3 : A047275.P5945346147382635457.a 3 = 7 := by
    simp only [A047275.P5945346147382635457.a]
    rw [SequenceMachineLib.rec_of_lt (n := 3) ([0, 1, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)]
    decide
  have hrec : ∀ k, ((k + 4 * ((k + 1) / 3) : ℕ) : ℤ) = A047275.P5945346147382635457.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp only [hb0, hb1, hb2, hb3] <;> norm_num
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([0, 1, 6, 7] : List ℤ).length ≤ k := by
          show 4 ≤ k
          omega
        have hstep : A047275.P5945346147382635457.a k = A047275.P5945346147382635457.a (k - 1) + A047275.P5945346147382635457.a (k - 3) - A047275.P5945346147382635457.a (k - 4) := by
          simp only [A047275.P5945346147382635457.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp only []
          rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega), if_pos (show k - 4 < k by omega)]
        rw [hstep, ← ih (k - 1) (by omega), ← ih (k - 3) (by omega), ← ih (k - 4) (by omega)]
        omega
  have ha : A047275.P12762854966470809765.a n = n + 4 * ((n + 1) / 3) := by
    simp only [A047275.P12762854966470809765.a, A047275.P12762854966470809765.f1, A047275.P12762854966470809765.f2, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth n
  simp only [A047275, Nat.add_sub_cancel]
  rw [ha]
  exact hrec n

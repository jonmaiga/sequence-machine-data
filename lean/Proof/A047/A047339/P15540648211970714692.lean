import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+3, (n+2)%7+n]` -/
theorem A047339.P15540648211970714692.correct : A047339.P15540648211970714692.Spec := by
  intro n
  have hp_iff : ∀ j : ℕ, (j + 3 < (j + 2) % 7 + j) ↔ (j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    omega
  have hpg : ∀ m : ℕ, ((7 * (m / 3) + (m % 3) + 2) + 3 <
      ((7 * (m / 3) + (m % 3) + 2) + 2) % 7 + (7 * (m / 3) + (m % 3) + 2)) := by
    intro m
    rw [hp_iff]
    have hmod : (7 * (m / 3) + (m % 3) + 2) % 7 = (m % 3) + 2 := by omega
    have hlt : m % 3 < 3 := Nat.mod_lt m (show 0 < 3 by norm_num)
    omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => j + 3 < (j + 2) % 7 + j)
      (7 * (m / 3) + (m % 3) + 2) = m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      by_cases hm3 : m % 3 = 2
      · set x := 7 * (m / 3) + (m % 3) + 2 with hxdef
        have hgnext : 7 * ((m + 1) / 3) + ((m + 1) % 3) + 2 = x + 5 := by omega
        have hxmod : x % 7 = 4 := by omega
        have t0 : x + 3 < (x + 2) % 7 + x := by
          rw [hp_iff]
          omega
        have t1 : ¬ ((x + 1) + 3 < ((x + 1) + 2) % 7 + (x + 1)) := by
          rw [hp_iff]
          omega
        have t2 : ¬ ((x + 2) + 3 < ((x + 2) + 2) % 7 + (x + 2)) := by
          rw [hp_iff]
          omega
        have t3 : ¬ ((x + 3) + 3 < ((x + 3) + 2) % 7 + (x + 3)) := by
          rw [hp_iff]
          omega
        have t4 : ¬ ((x + 4) + 3 < ((x + 4) + 2) % 7 + (x + 4)) := by
          rw [hp_iff]
          omega
        have s1 : Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 1) =
            Nat.count (fun j => j + 3 < (j + 2) % 7 + j) x + 1 := by
          rw [Nat.count_succ]
          simp [t0]
        have s2 : Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 2) =
            Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 1) := by
          have e : x + 2 = (x + 1) + 1 := by omega
          rw [e, Nat.count_succ]
          simp [t1]
        have s3 : Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 3) =
            Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 2) := by
          have e : x + 3 = (x + 2) + 1 := by omega
          rw [e, Nat.count_succ]
          simp [t2]
        have s4 : Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 4) =
            Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 3) := by
          have e : x + 4 = (x + 3) + 1 := by omega
          rw [e, Nat.count_succ]
          simp [t3]
        have s5 : Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 5) =
            Nat.count (fun j => j + 3 < (j + 2) % 7 + j) (x + 4) := by
          have e : x + 5 = (x + 4) + 1 := by omega
          rw [e, Nat.count_succ]
          simp [t4]
        rw [hgnext, s5, s4, s3, s2, s1, ih]
      · have hgnext : 7 * ((m + 1) / 3) + ((m + 1) % 3) + 2 =
            (7 * (m / 3) + (m % 3) + 2) + 1 := by omega
        rw [hgnext, Nat.count_succ]
        simp [hpg m, ih]
  have hB : ∀ m : ℕ, A047339.P14315633760646662671.a m =
      ((7 * (m / 3) + (m % 3) + 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · have hlen : ([2, 3, 4, 9] : List ℤ).length = 4 := rfl
        have hlt : m < ([2, 3, 4, 9] : List ℤ).length := by rw [hlen]; omega
        have hseed := SequenceMachineLib.rec_of_lt ([2, 3, 4, 9] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
        simp only [A047339.P14315633760646662671.a]
        rw [hseed]
        interval_cases m <;> norm_num
      · have hlen : ([2, 3, 4, 9] : List ℤ).length = 4 := rfl
        have hge : ([2, 3, 4, 9] : List ℤ).length ≤ m := by rw [hlen]; omega
        have h1 : m - 1 < m := by omega
        have h3 : m - 3 < m := by omega
        have h4 : m - 4 < m := by omega
        have hstep : A047339.P14315633760646662671.a m =
            A047339.P14315633760646662671.a (m - 1) +
            A047339.P14315633760646662671.a (m - 3) -
            A047339.P14315633760646662671.a (m - 4) := by
          have hrec := SequenceMachineLib.rec_of_le ([2, 3, 4, 9] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hge
          simpa [A047339.P14315633760646662671.a, h1, h3, h4] using hrec
        rw [hstep, ih (m - 1) h1, ih (m - 3) h3, ih (m - 4) h4]
        push_cast
        omega
  have hnth : Nat.nth (fun j => j + 3 < (j + 2) % 7 + j) n =
      7 * (n / 3) + (n % 3) + 2 := by
    have key := @Nat.nth_count (fun j : ℕ => j + 3 < (j + 2) % 7 + j) _
      (7 * (n / 3) + (n % 3) + 2) (hpg n)
    rw [hcount n] at key
    exact key
  have hfun : (fun j => P15540648211970714692.f1 j < P15540648211970714692.f2 j) =
      (fun j => j + 3 < (j + 2) % 7 + j) := by
    funext j
    simp only [P15540648211970714692.f1, P15540648211970714692.f2,
      SequenceMachineLib.memo_apply]
  have ha : P15540648211970714692.a n = 7 * (n / 3) + (n % 3) + 2 := by
    simp only [P15540648211970714692.a, SequenceMachineLib.memo_apply, hfun,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hspec : A047339 (n + 1) = ((7 * (n / 3) + (n % 3) + 2 : ℕ) : ℤ) := by
    simpa [A047339, Nat.add_sub_cancel] using hB n
  rw [ha, hspec]

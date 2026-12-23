import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+1, (n+3)%7+n]` -/
theorem A047287.P473960297394684764.correct : A047287.P473960297394684764.Spec := by
  intro n
  set q : ℕ → Prop := fun j => j % 7 ≠ 4 ∧ j % 7 ≠ 5 with hq
  have hpred : (fun j => P473960297394684764.f1 j < P473960297394684764.f2 j) = q := by
    funext j
    apply propext
    simp only [P473960297394684764.f1, P473960297394684764.f2,
      SequenceMachineLib.memo_apply, hq]
    omega
  have count_add7 : ∀ m, Nat.count q (m + 7) = Nat.count q m + 5 := by
    intro m
    have hexp : Nat.count q (m + 7) = Nat.count q m + (if q m then 1 else 0) +
        (if q (m + 1) then 1 else 0) + (if q (m + 2) then 1 else 0) +
        (if q (m + 3) then 1 else 0) + (if q (m + 4) then 1 else 0) +
        (if q (m + 5) then 1 else 0) + (if q (m + 6) then 1 else 0) := by
      have s0 : Nat.count q (m + 1) = Nat.count q m + (if q m then 1 else 0) :=
        Nat.count_succ q m
      have s1 : Nat.count q (m + 2) = Nat.count q (m + 1) + (if q (m + 1) then 1 else 0) :=
        Nat.count_succ q (m + 1)
      have s2 : Nat.count q (m + 3) = Nat.count q (m + 2) + (if q (m + 2) then 1 else 0) :=
        Nat.count_succ q (m + 2)
      have s3 : Nat.count q (m + 4) = Nat.count q (m + 3) + (if q (m + 3) then 1 else 0) :=
        Nat.count_succ q (m + 3)
      have s4 : Nat.count q (m + 5) = Nat.count q (m + 4) + (if q (m + 4) then 1 else 0) :=
        Nat.count_succ q (m + 4)
      have s5 : Nat.count q (m + 6) = Nat.count q (m + 5) + (if q (m + 5) then 1 else 0) :=
        Nat.count_succ q (m + 5)
      have s6 : Nat.count q (m + 7) = Nat.count q (m + 6) + (if q (m + 6) then 1 else 0) :=
        Nat.count_succ q (m + 6)
      rw [s6, s5, s4, s3, s2, s1, s0]
    have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨
        m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm | hm <;> rw [hexp] <;>
      simp [hq, Nat.add_mod, hm] <;> omega
  have hshift : ∀ m, 7 * ((m + 5) / 5) +
        (if (m + 5) % 5 = 0 then 0 else if (m + 5) % 5 = 1 then 1 else
          if (m + 5) % 5 = 2 then 2 else if (m + 5) % 5 = 3 then 3 else 6) =
      (7 * (m / 5) + (if m % 5 = 0 then 0 else if m % 5 = 1 then 1 else
        if m % 5 = 2 then 2 else if m % 5 = 3 then 3 else 6)) + 7 := by
    intro m
    have hd : (m + 5) / 5 = m / 5 + 1 := by omega
    have hm5 : (m + 5) % 5 = m % 5 := by omega
    rw [hd, hm5]
    ring
  have hcount : ∀ n, Nat.count q (7 * (n / 5) +
        (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
          if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6)) = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hc with h | h | h | h | h <;> subst h <;> decide
      · have hih := ih (n - 5) (by omega)
        have hsh := hshift (n - 5)
        rw [show n - 5 + 5 = n by omega] at hsh
        rw [hsh, count_add7, hih]
        omega
  have hp_e : ∀ n, q (7 * (n / 5) +
        (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
          if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6)) := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr <;> simp [hq, hr] <;> omega
  have hnth : ∀ n, Nat.nth q n = 7 * (n / 5) +
        (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
          if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6) := by
    intro n
    have h1 := Nat.nth_count (hp_e n)
    rw [hcount n] at h1
    exact h1
  have hseq : ∀ n, A047287.P1044627375723699757.a n =
      ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
        if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : n < 6
      · interval_cases n <;> norm_num [A047287.P1044627375723699757.a,
          SequenceMachineLib.rec_of_lt]
      · have hge : 6 ≤ n := by omega
        have hrec : A047287.P1044627375723699757.a n =
            A047287.P1044627375723699757.a (n - 1) +
            A047287.P1044627375723699757.a (n - 5) -
            A047287.P1044627375723699757.a (n - 6) := by
          have hle : ([0, 1, 2, 3, 6, 7] : List ℤ).length ≤ n := by
            show 6 ≤ n
            omega
          have h := SequenceMachineLib.rec_of_le [0, 1, 2, 3, 6, 7]
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hle
          simpa [A047287.P1044627375723699757.a, show n - 1 < n by omega,
            show n - 5 < n by omega, show n - 6 < n by omega] using h
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        have hEn : 7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
              if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6) =
            (7 * ((n - 5) / 5) + (if (n - 5) % 5 = 0 then 0 else
              if (n - 5) % 5 = 1 then 1 else if (n - 5) % 5 = 2 then 2 else
                if (n - 5) % 5 = 3 then 3 else 6)) + 7 := by
          have hsh := hshift (n - 5)
          rwa [show n - 5 + 5 = n by omega] at hsh
        have hEn1 : 7 * ((n - 1) / 5) + (if (n - 1) % 5 = 0 then 0 else
              if (n - 1) % 5 = 1 then 1 else if (n - 1) % 5 = 2 then 2 else
                if (n - 1) % 5 = 3 then 3 else 6) =
            (7 * ((n - 6) / 5) + (if (n - 6) % 5 = 0 then 0 else
              if (n - 6) % 5 = 1 then 1 else if (n - 6) % 5 = 2 then 2 else
                if (n - 6) % 5 = 3 then 3 else 6)) + 7 := by
          have hsh := hshift (n - 6)
          rwa [show n - 6 + 5 = n - 1 by omega] at hsh
        have hc1 : ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
              if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6) : ℕ) : ℤ) =
            ((7 * ((n - 5) / 5) + (if (n - 5) % 5 = 0 then 0 else
              if (n - 5) % 5 = 1 then 1 else if (n - 5) % 5 = 2 then 2 else
                if (n - 5) % 5 = 3 then 3 else 6) : ℕ) : ℤ) + 7 := by
          exact_mod_cast hEn
        have hc2 : ((7 * ((n - 1) / 5) + (if (n - 1) % 5 = 0 then 0 else
              if (n - 1) % 5 = 1 then 1 else if (n - 1) % 5 = 2 then 2 else
                if (n - 1) % 5 = 3 then 3 else 6) : ℕ) : ℤ) =
            ((7 * ((n - 6) / 5) + (if (n - 6) % 5 = 0 then 0 else
              if (n - 6) % 5 = 1 then 1 else if (n - 6) % 5 = 2 then 2 else
                if (n - 6) % 5 = 3 then 3 else 6) : ℕ) : ℤ) + 7 := by
          exact_mod_cast hEn1
        rw [hrec, ih1, ih5, ih6, hc1, hc2]
        ring
  have ha : P473960297394684764.a n = 7 * (n / 5) +
        (if n % 5 = 0 then 0 else if n % 5 = 1 then 1 else
          if n % 5 = 2 then 2 else if n % 5 = 3 then 3 else 6) := by
    simp only [P473960297394684764.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
    exact hnth n
  rw [ha]
  simp only [A047287, Nat.add_sub_cancel]
  rw [hseq n]

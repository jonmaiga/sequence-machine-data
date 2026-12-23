import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, (n+3)%7+n]` -/
theorem A047361.P1377891158146739118.correct : A047361.P1377891158146739118.Spec := by
  have key : ∀ n : ℕ, (2 < ((n + 3 * (n / 4)) + 3) % 7) ∧
          Nat.count (fun j : ℕ => 2 < (j + 3) % 7) (n + 3 * (n / 4)) = n := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num
      · simp
    | succ n ih =>
      obtain ⟨ihp, ihc⟩ := ih
      by_cases hn : n % 4 = 3
      · have hv : (n + 1) + 3 * ((n + 1) / 4) = (n + 3 * (n / 4)) + 4 := by omega
        have h2 : ¬ (2 < ((n + 3 * (n / 4) + 1) + 3) % 7) := by omega
        have h3 : ¬ (2 < ((n + 3 * (n / 4) + 2) + 3) % 7) := by omega
        have h4 : ¬ (2 < ((n + 3 * (n / 4) + 3) + 3) % 7) := by omega
        have c1 : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 3 * (n / 4)) + 1) = n + 1 := by
          rw [Nat.count_succ]
          simp [ihc, ihp]
        have c2 : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 3 * (n / 4)) + 2) = n + 1 := by
          rw [show (n + 3 * (n / 4)) + 2 = ((n + 3 * (n / 4)) + 1) + 1 by omega,
            Nat.count_succ]
          simp [c1, h2]
        have c3 : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 3 * (n / 4)) + 3) = n + 1 := by
          rw [show (n + 3 * (n / 4)) + 3 = ((n + 3 * (n / 4)) + 2) + 1 by omega,
            Nat.count_succ]
          simp [c2, h3]
        have c4 : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 3 * (n / 4)) + 4) = n + 1 := by
          rw [show (n + 3 * (n / 4)) + 4 = ((n + 3 * (n / 4)) + 3) + 1 by omega,
            Nat.count_succ]
          simp [c3, h4]
        have hceq : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 1) + 3 * ((n + 1) / 4)) = n + 1 := by
          rw [hv]
          exact c4
        refine ⟨by omega, ?_⟩
        exact hceq
      · have hv1 : (n + 1) + 3 * ((n + 1) / 4) = (n + 3 * (n / 4)) + 1 := by omega
        have hceq : Nat.count (fun j : ℕ => 2 < (j + 3) % 7)
            ((n + 1) + 3 * ((n + 1) / 4)) = n + 1 := by
          rw [hv1, Nat.count_succ]
          simp [ihc, ihp]
        refine ⟨by omega, ?_⟩
        exact hceq
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have h1 : 4 * (n / 4) ≤ n := by omega
      have h1q : ((4 * (n / 4) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      linarith
    · have h1 : n < 4 * ((n / 4) + 1) := by omega
      have h1q : (n : ℚ) < ((4 * ((n / 4) + 1) : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      linarith
  have hnth : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (k : ℕ),
      (∀ j, p j ↔ q j) → SequenceMachineLib.nth p k =
        SequenceMachineLib.nth q k := by
    intro p q ip iq k h
    have hpq : p = q := funext fun j => propext (h j)
    subst hpq
    have hi : ip = iq := Subsingleton.elim _ _
    cases hi
    rfl
  intro n
  obtain ⟨hpv, hcount⟩ := key n
  have hequiv : ∀ j : ℕ, (P1377891158146739118.f1 j < P1377891158146739118.f2 j) ↔
      (2 < (j + 3) % 7) := by
    intro j
    simp only [P1377891158146739118.f1, P1377891158146739118.f2,
      SequenceMachineLib.memo_apply]
    omega
  have hnthv : SequenceMachineLib.nth (fun j : ℕ => 2 < (j + 3) % 7) n =
      n + 3 * (n / 4) := by
    rw [SequenceMachineLib.nth_eq]
    have hpv' : (fun j : ℕ => 2 < (j + 3) % 7) (n + 3 * (n / 4)) := hpv
    have h : Nat.nth (fun j : ℕ => 2 < (j + 3) % 7)
          (Nat.count (fun j : ℕ => 2 < (j + 3) % 7) (n + 3 * (n / 4))) =
        n + 3 * (n / 4) :=
      Nat.nth_count (p := fun j : ℕ => 2 < (j + 3) % 7) hpv'
    rw [hcount] at h
    exact h
  have hEq : SequenceMachineLib.nth
      (fun j : ℕ => P1377891158146739118.f1 j < P1377891158146739118.f2 j) n =
      n + 3 * (n / 4) := by
    rw [hnth _ _ n hequiv]
    exact hnthv
  simp only [P1377891158146739118.a, A047361, P13751878751282116356.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hEq, hfloor n]
  push_cast
  ring

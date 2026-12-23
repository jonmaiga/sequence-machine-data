import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(1, n)/3]` -/
theorem A047233.P11989922002130478290.correct : A047233.P11989922002130478290.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hp0 : ∀ j : ℕ, ((n : ℚ) < P11989922002130478290.f1 j) ↔
      3 * n < Nat.lor 1 j := by
    intro j
    simp only [P11989922002130478290.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have h2 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    · intro h
      have h1 : (((3 * n : ℕ)) : ℚ) < ((Nat.lor 1 j : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h1
      linarith
  have hp : ∀ j : ℕ, ((n : ℚ) < P11989922002130478290.f1 j) ↔
      3 * n < 2 * (j / 2) + 1 := by
    intro j
    rw [hp0 j, hlor j]
  have hm_p : (n : ℚ) < P11989922002130478290.f1 (3 * n + 1 - (n + 1) % 2) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < 3 * n + 1 - (n + 1) % 2 →
      ¬ ((n : ℚ) < P11989922002130478290.f1 j) := by
    intro j hj hpj
    rw [hp] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ ((n : ℚ) < P11989922002130478290.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P11989922002130478290.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ ((n : ℚ) < P11989922002130478290.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ ((n : ℚ) < P11989922002130478290.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => (n : ℚ) < P11989922002130478290.f1 j)
      (3 * n + 1 - (n + 1) % 2) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => (n : ℚ) < P11989922002130478290.f1 j) 0 =
      3 * n + 1 - (n + 1) % 2 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P11989922002130478290.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha_eq : P11989922002130478290.a n = 3 * n + 1 - (n + 1) % 2 := by
    simp only [P11989922002130478290.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth]
  have hb : ∀ k : ℕ, P16963656262737619274.a k =
      ((3 * k + 1 - (k + 1) % 2 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero =>
          have h0 : P16963656262737619274.a 0 = 0 := by
            have hrec := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
              (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
            simpa [P16963656262737619274.a] using hrec
          rw [h0]
          norm_num
      | succ k =>
          have ihk := ih k (by omega)
          have hsucc : P16963656262737619274.a (k + 1) =
              6 * ((k : ℤ) + 1 + 1) - P16963656262737619274.a k - 8 := by
            have hle : ([(0 : ℤ)]).length ≤ k + 1 := by simp
            have hrec := SequenceMachineLib.rec_of_le ([0] : List ℤ)
              (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := k + 1) hle
            simpa [P16963656262737619274.a] using hrec
          rw [hsucc, ihk]
          omega
  rw [ha_eq]
  simp only [A047233, Nat.add_sub_cancel]
  rw [hb n]

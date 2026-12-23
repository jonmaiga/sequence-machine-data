import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[3*or(1, n)+2]` -/
theorem A047226.P9888813099163245406.correct : A047226.P9888813099163245406.Spec := by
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
  have hf1 : ∀ j : ℕ, P9888813099163245406.f1 j = 3 * Nat.lor 1 j + 2 := by
    intro j
    simp only [P9888813099163245406.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P9888813099163245406.f1 j ≠ x) ↔ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro h hx
      apply h (2 * (x / 6))
      rw [hf1, hlor]
      omega
    · intro hx j
      rw [hf1, hlor]
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P9888813099163245406.f1 j ≠ x) m = m - m / 6 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 5
      · have hpm : ¬ ∀ j, P9888813099163245406.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P9888813099163245406.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hndecomp : n = 5 * (n / 5) + n % 5 := by omega
  have hr5 : n % 5 < 5 := by omega
  have hc_eq : 6 * n / 5 = 6 * (n / 5) + n % 5 := by omega
  have hpC : ∀ j, P9888813099163245406.f1 j ≠ 6 * n / 5 :=
    (hp_iff _).mpr (by rw [hc_eq]; omega)
  have hcountC : Nat.count (fun x => ∀ j, P9888813099163245406.f1 j ≠ x)
      (6 * n / 5) = n := by
    rw [hcount, hc_eq]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P9888813099163245406.f1 j ≠ x) n =
      6 * n / 5 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P9888813099163245406.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P9888813099163245406.a k =
      Nat.nth (fun x => ∀ j, P9888813099163245406.f1 j ≠ x) k := by
    intro k
    simp only [P9888813099163245406.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hfloor : ⌊(6 * (n : ℚ)) / 5⌋ = (((6 * n / 5 : ℕ)) : ℤ) := by
    set d := 6 * n / 5 with hddef
    set r := 6 * n % 5 with hrdef
    have hdecomp : 6 * n = 5 * d + r := by omega
    have hr5N : r < 5 := by omega
    have hdecompQ : (6 * (n : ℚ)) = 5 * (d : ℚ) + (r : ℚ) := by exact_mod_cast hdecomp
    have hr5Q : (r : ℚ) < 5 := by exact_mod_cast hr5N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    push_cast
    constructor <;> linarith
  have hrhs : A047226 (n + 1) = ⌊(6 * (n : ℚ)) / 5⌋ := rfl
  rw [ha_eq n, hnth, hrhs, hfloor]

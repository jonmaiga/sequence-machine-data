import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=1` -/
theorem A047281.P16084260582393002726.correct : A047281.P16084260582393002726.Spec := by
  have hf0 : P16084260582393002726.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 1]) (step := fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P16084260582393002726.f1] using h
  have hf1 : P16084260582393002726.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 1]) (step := fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P16084260582393002726.f1] using h
  have hf2 : P16084260582393002726.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 1]) (step := fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P16084260582393002726.f1] using h
  have hf3 : P16084260582393002726.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) (seeds := [0, 3, 3, 1]) (step := fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P16084260582393002726.f1] using h
  have hf_step : ∀ n, 4 ≤ n → P16084260582393002726.f1 n = P16084260582393002726.f1 (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) (seeds := [0, 3, 3, 1]) (step := fun n f1 => f1 (n - 3)) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P16084260582393002726.f1, hlt] using h
  have hf_eq : ∀ n, P16084260582393002726.f1 n = if n = 0 then 0 else if n % 3 = 0 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hih := ih (n - 3) (by omega)
        rw [hf_step n (by omega), hih]
        have hmod : (n - 3) % 3 = n % 3 := by omega
        have h1 : n - 3 ≠ 0 := by omega
        have h2 : n ≠ 0 := by omega
        simp [h1, h2, hmod]
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    have hcast : (((n / 3 : ℕ) : ℤ) : ℚ) = ((n / 3 : ℕ) : ℚ) := by
      rw [Int.cast_natCast]
    rw [hcast]
    constructor
    · have hle : n / 3 * 3 ≤ n := Nat.div_mul_le_self n 3
      have hle_q : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast hle
      linarith
    · have hdecomp_nat : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
      have hdecomp_q : 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hdecomp_nat
      have hlt_q : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast Nat.mod_lt n (show 0 < 3 by norm_num)
      linarith
  have ha_succ : ∀ n, P16084260582393002726.a (n + 1) = P16084260582393002726.a n + P16084260582393002726.f1 (n + 1) := by
    intro n
    have hsum := Finset.sum_range_succ (fun j => P16084260582393002726.f1 j) (n + 1)
    simpa only [P16084260582393002726.a, SequenceMachineLib.memo_apply] using hsum
  have hmain : ∀ n, (P16084260582393002726.a n : ℤ) = 3 * (n : ℤ) - 2 * ((n / 3 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [P16084260582393002726.a, hf0]
    | succ n ih =>
      have hne : n + 1 ≠ 0 := by omega
      rw [ha_succ n]
      push_cast only [Nat.cast_add]
      rw [ih, hf_eq (n + 1)]
      by_cases hmod : (n + 1) % 3 = 0
      · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        simp only [if_neg hne, if_pos hmod]
        rw [hdiv]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        simp only [if_neg hne, if_neg hmod]
        rw [hdiv]
        push_cast
        ring
  intro n
  rw [hmain n]
  simp [A047281, A047281.P516580499956932432.a, hfloor n]

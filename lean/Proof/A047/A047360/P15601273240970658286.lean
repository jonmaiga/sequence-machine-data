import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)^a(n-1)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047360.P15601273240970658286.correct : A047360.P15601273240970658286.Spec := by
  intro n
  have hf0 : P15601273240970658286.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P15601273240970658286.f1] using h
  have hf1 : P15601273240970658286.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P15601273240970658286.f1] using h
  have hf2 : P15601273240970658286.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P15601273240970658286.f1] using h
  have hf3 : P15601273240970658286.f1 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P15601273240970658286.f1] using h
  have hf_rec : ∀ k, 4 ≤ k →
      P15601273240970658286.f1 k =
        P15601273240970658286.f1 (k - 3) ^ P15601273240970658286.f1 (k - 1) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 1, 1, 5] : List ℕ)
      (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := k) (by simpa using hk)
    simpa [P15601273240970658286.f1, show k - 3 < k by omega,
      show k - 1 < k by omega] using h
  have hf_formula : ∀ k, P15601273240970658286.f1 k =
      if k = 0 then 1 else if k % 3 = 0 then 5 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        have hk10 : k - 1 ≠ 0 := by omega
        rw [hf_rec k hk4, ih (k - 3) (by omega), ih (k - 1) (by omega)]
        by_cases hmod : k % 3 = 0
        · have h1 : (k - 3) % 3 = 0 := by omega
          have h2 : (k - 1) % 3 ≠ 0 := by omega
          simp [hk0, hk30, hk10, hmod, h1, h2]
        · have h1 : (k - 3) % 3 ≠ 0 := by omega
          simp [hk0, hk30, hk10, hmod, h1]
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P15601273240970658286.f1 j =
      k + 1 + 4 * (k / 3) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf_formula (k + 1)]
      have hk0 : k + 1 ≠ 0 := by omega
      by_cases hmod : (k + 1) % 3 = 0
      · have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [if_neg hk0, if_pos hmod, hdiv]
        ring
      · have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [if_neg hk0, if_neg hmod, hdiv]
        ring
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hle_nat : 3 * (n / 3) ≤ n := by omega
    have hlt_nat : n < 3 * (n / 3 + 1) := by omega
    have hle : 3 * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle_nat
    have hlt : (n : ℚ) < 3 * (((n / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast hlt_nat
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [P15601273240970658286.a, A047360,
    A047360.P1163644791764173806.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hfloor]
  push_cast
  ring

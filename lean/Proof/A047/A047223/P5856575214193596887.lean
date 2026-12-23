import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047223.P5856575214193596887.correct : A047223.P5856575214193596887.Spec := by
  have hf0 : P5856575214193596887.f1 0 = 1 := by
    simp [P5856575214193596887.f1, SequenceMachineLib.rec_of_lt]
  have hf1v : P5856575214193596887.f1 1 = 1 := by
    simp [P5856575214193596887.f1, SequenceMachineLib.rec_of_lt]
  have hf2v : P5856575214193596887.f1 2 = 1 := by
    simp [P5856575214193596887.f1, SequenceMachineLib.rec_of_lt]
  have hf3v : P5856575214193596887.f1 3 = 3 := by
    simp [P5856575214193596887.f1, SequenceMachineLib.rec_of_lt]
  have hf_rec : ∀ n : ℕ, 4 ≤ n →
      P5856575214193596887.f1 n = P5856575214193596887.f1 (n - 3) := by
    intro n hn
    have hlen : ([1, 1, 1, 3] : List ℕ).length ≤ n := by simpa using hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le (n := n) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) hlen
    simpa [P5856575214193596887.f1, hlt] using h
  have hf : ∀ n : ℕ, P5856575214193596887.f1 n =
      if n = 0 then 1 else if n % 3 = 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1v, hf2v, hf3v]
      · have hn4 : 4 ≤ n := by omega
        rw [hf_rec n hn4, ih (n - 3) (by omega)]
        have hmod : (n - 3) % 3 = n % 3 := by omega
        have hn0 : n ≠ 0 := by omega
        have hn30 : n - 3 ≠ 0 := by omega
        simp [hn0, hn30, hmod]
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    have hdecomp_nat : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hdecomp : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h : ((3 * (n / 3) + n % 3 : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast hdecomp_nat
      push_cast at h
      linarith
    have hmod_nonneg : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    have hmod_lt_q : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmod_lt
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha : ∀ n : ℕ, ((P5856575214193596887.a n : ℕ) : ℤ) =
      2 * ((n / 3 : ℕ) : ℤ) + (n : ℤ) + 1 := by
    intro n
    induction n with
    | zero => simp [P5856575214193596887.a, hf0]
    | succ n ih =>
      have hsum : P5856575214193596887.a (n + 1) =
          P5856575214193596887.a n + P5856575214193596887.f1 (n + 1) := by
        simp [P5856575214193596887.a, Finset.sum_range_succ]
      have hf_succ : P5856575214193596887.f1 (n + 1) =
          if (n + 1) % 3 = 0 then 3 else 1 := by
        rw [hf (n + 1)]
        simp
      have hcast : ((P5856575214193596887.a (n + 1) : ℕ) : ℤ) =
          ((P5856575214193596887.a n : ℕ) : ℤ) +
            ((P5856575214193596887.f1 (n + 1) : ℕ) : ℤ) := by
        simp [hsum]
      rw [hcast, ih, hf_succ]
      by_cases hmod : (n + 1) % 3 = 0
      · have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        rw [if_pos hmod, hdiv]
        push_cast
        ring
      · have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [if_neg hmod, hdiv]
        push_cast
        ring
  intro n
  simp only [A047223, A047223.P7534616584620956338.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [ha n, hfloor n]
  push_cast
  ring

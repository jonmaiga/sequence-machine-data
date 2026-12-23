import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=2` -/
theorem A047390.P11536910521096439294.correct : A047390.P11536910521096439294.Spec := by
  have h0 : P11536910521096439294.f1 0 = 0 := by
    simp [P11536910521096439294.f1, SequenceMachineLib.rec_of_lt]
  have h1 : P11536910521096439294.f1 1 = 3 := by
    simp [P11536910521096439294.f1, SequenceMachineLib.rec_of_lt]
  have h2 : P11536910521096439294.f1 2 = 2 := by
    simp [P11536910521096439294.f1, SequenceMachineLib.rec_of_lt]
  have h3 : P11536910521096439294.f1 3 = 2 := by
    simp [P11536910521096439294.f1, SequenceMachineLib.rec_of_lt]
  have hf : ∀ m : ℕ, P11536910521096439294.f1 m =
      if m = 0 then 0 else if m % 3 = 1 then 3 else 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp [h0, h1, h2, h3]
      · have hm4 : 4 ≤ m := by omega
        have hlt : m - 3 < m := by omega
        have hlen : ([0, 3, 2, 2] : List ℕ).length ≤ m := by
          simp
          omega
        have hrec : P11536910521096439294.f1 m =
            P11536910521096439294.f1 (m - 3) := by
          have h := SequenceMachineLib.rec_of_le (n := m)
            ([0, 3, 2, 2] : List ℕ) (fun n f => f (n - 3)) hlen
          simpa [P11536910521096439294.f1, hlt] using h
        rw [hrec, ih (m - 3) (by omega)]
        have hne1 : m ≠ 0 := by omega
        have hne2 : m - 3 ≠ 0 := by omega
        have hmod : (m - 3) % 3 = m % 3 := by omega
        simp [hne1, hne2, hmod]
  have ha : ∀ n : ℕ, P11536910521096439294.a n = 2 * n + (n + 2) / 3 := by
    intro n
    induction n with
    | zero => simp [P11536910521096439294.a, Finset.sum_range_succ, h0]
    | succ n ih =>
      have hsum : P11536910521096439294.a (n + 1) =
          P11536910521096439294.a n + P11536910521096439294.f1 (n + 1) := by
        simp [P11536910521096439294.a, Finset.sum_range_succ]
      have hf' : P11536910521096439294.f1 (n + 1) =
          if (n + 1) % 3 = 1 then 3 else 2 := by
        rw [hf (n + 1)]
        simp
      rw [hsum, ih, hf']
      by_cases hc : (n + 1) % 3 = 1
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        omega
  intro n
  have hle1 : n ≤ 3 * ((n + 2) / 3) := by omega
  have hle2 : 3 * ((n + 2) / 3) ≤ n + 2 := by omega
  have hceil : ⌈(n : ℚ) / 3⌉ = (((n + 2) / 3 : ℕ) : ℤ) := by
    have h1q : (n : ℚ) ≤ 3 * (((n + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast hle1
    have h2q : 3 * (((n + 2) / 3 : ℕ) : ℚ) ≤ (n : ℚ) + 2 := by exact_mod_cast hle2
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  rw [ha n]
  simp only [A047390, A047390.P16633236360033250436.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hceil]
  push_cast
  ring

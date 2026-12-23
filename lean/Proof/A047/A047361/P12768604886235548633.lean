import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047361.P12768604886235548633.correct : A047361.P12768604886235548633.Spec := by
  have hf_aux : ∀ N : ℕ, ∀ k : ℕ, k < N →
        P12768604886235548633.f1 k =
          if k = 0 then 0 else if k % 4 = 0 then 4 else 1 := by
    intro N
    induction N with
    | zero =>
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    | succ N ihN =>
      intro k hk
      by_cases hk5 : k < 5
      · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 1, 4]
          (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := k)
          (by show k < 5; exact hk5)
        interval_cases k <;> simpa [P12768604886235548633.f1] using h
      · have hk5' : 5 ≤ k := by omega
        have h4lt : k - 4 < k := by omega
        have h1lt : k - 1 < k := by omega
        have hrec : P12768604886235548633.f1 k =
            P12768604886235548633.f1 (k - 4) ^ P12768604886235548633.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 1, 4]
            (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := k)
            (by show 5 ≤ k; omega)
          simpa [P12768604886235548633.f1, h4lt, h1lt] using h
        have ha := ihN (k - 4) (by omega)
        have hb := ihN (k - 1) (by omega)
        rw [hrec, ha, hb]
        have d1 : k - 4 ≠ 0 := by omega
        have d2 : k - 1 ≠ 0 := by omega
        have dk : k ≠ 0 := by omega
        by_cases hm : k % 4 = 0
        · have e1 : (k - 4) % 4 = 0 := by omega
          have e2 : ¬ (k - 1) % 4 = 0 := by omega
          simp [d1, d2, dk, e1, e2, hm]
        · have e1 : ¬ (k - 4) % 4 = 0 := by omega
          simp [d1, dk, e1, hm]
  have hf : ∀ k : ℕ, P12768604886235548633.f1 k =
      if k = 0 then 0 else if k % 4 = 0 then 4 else 1 :=
    fun k => hf_aux (k + 1) k (by omega)
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P12768604886235548633.f1 j) =
      n + 3 * (n / 4) := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ, hf]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf (n + 1)]
      by_cases hm : (n + 1) % 4 = 0
      · have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
        rw [if_neg (by omega), if_pos hm, hdiv]
        omega
      · have hdiv : (n + 1) / 4 = n / 4 := by omega
        rw [if_neg (by omega), if_neg hm, hdiv]
        omega
  intro n
  have hfloor : ⌊(n : ℚ) / 4⌋ = (((n / 4) : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hle : (n / 4) * 4 ≤ n := by omega
    have hlt : n < (n / 4 + 1) * 4 := by omega
    have hleQ : ((n / 4 : ℕ) : ℚ) * 4 ≤ (n : ℚ) := by exact_mod_cast hle
    have hltQ : (n : ℚ) < (((n / 4 : ℕ) : ℚ) + 1) * 4 := by exact_mod_cast hlt
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [A047361.P12768604886235548633.a, A047361,
    A047361.P13751878751282116356.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hfloor]
  push_cast
  ring

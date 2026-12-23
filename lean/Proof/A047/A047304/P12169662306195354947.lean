import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A245477(abs(1-n))]` -/
theorem A047304.P12169662306195354947.correct : A047304.P12169662306195354947.Spec := by
  have hb : ∀ n, A245477.P15298588756038265999.a n = if n % 6 = 5 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [A245477.P15298588756038265999.a, SequenceMachineLib.rec_of_lt]
      · have hrec : A245477.P15298588756038265999.a n =
            A245477.P15298588756038265999.a (n - 6) := by
          have hlen : ([1, 1, 1, 1, 1, 2] : List ℕ).length ≤ n := by
            simp only [List.length_cons, List.length_nil]
            omega
          simp only [A245477.P15298588756038265999.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          dsimp only
          rw [if_pos (by omega)]
        rw [hrec, ih (n - 6) (by omega)]
        have hmod : (n - 6) % 6 = n % 6 := by omega
        rw [hmod]
  have hfloor : ∀ n : ℕ, ⌊((n : ℚ) + 6) / 6⌋ = (((n + 6) / 6 : ℕ) : ℤ) := by
    intro n
    have hdecomp_nat : 6 * ((n + 6) / 6) + (n + 6) % 6 = n + 6 :=
      Nat.div_add_mod (n + 6) 6
    have hr : (n + 6) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hdecomp : ((n : ℚ) + 6) =
        6 * (((n + 6) / 6 : ℕ) : ℚ) + (((n + 6) % 6 : ℕ) : ℚ) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hdecomp_nat
      push_cast at h
      push_cast
      linarith
    have hdecomp_div : ((n : ℚ) + 6) / 6 =
        (((n + 6) / 6 : ℕ) : ℚ) + (((n + 6) % 6 : ℕ) : ℚ) / 6 := by
      rw [hdecomp]
      ring
    have hr0 : (0 : ℚ) ≤ (((n + 6) % 6 : ℕ) : ℚ) / 6 := by positivity
    have hr1 : (((n + 6) % 6 : ℕ) : ℚ) / 6 < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℚ) < 6)]
      exact_mod_cast hr
    rw [hdecomp_div, Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hf0 : P12169662306195354947.f1 0 = 1 := by
    have h1 : |(1 : ℤ) - (((0 : ℕ) : ℤ))|.toNat = 1 := by decide
    simp only [P12169662306195354947.f1, SequenceMachineLib.memo_apply, A245477, h1, hb 1]
    norm_num
  have hf_succ : ∀ n, P12169662306195354947.f1 (n + 1) =
      if n % 6 = 5 then (2 : ℤ) else 1 := by
    intro n
    have hto : |(1 : ℤ) - (((n + 1 : ℕ) : ℤ))|.toNat = n := by
      have h1 : (1 : ℤ) - (((n + 1 : ℕ) : ℤ)) = -((n : ℤ)) := by push_cast; ring
      rw [h1]
      simp
    simp only [P12169662306195354947.f1, SequenceMachineLib.memo_apply, A245477, hto, hb n]
    split_ifs <;> norm_num
  have hsum : ∀ n, (∑ j ∈ Finset.range (n + 1), P12169662306195354947.f1 j) =
      (n : ℤ) + (((n + 6) / 6 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [Finset.sum_range_succ, hf0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hf_succ n]
      have hdiv : (n + 1 + 6) / 6 =
          (n + 6) / 6 + (if n % 6 = 5 then 1 else 0) := by
        split_ifs with h <;> omega
      rw [hdiv]
      by_cases h : n % 6 = 5 <;> simp [h] <;> push_cast <;> ring
  have hRHS : ∀ n : ℕ, A047304 (n + 1) = (n : ℤ) + ⌊((n : ℚ) + 6) / 6⌋ := by
    intro n
    simp [A047304, A047304.P14150596688592635380.a]
  intro n
  simp only [P12169662306195354947.a, SequenceMachineLib.memo_apply, hsum n, hRHS n, hfloor n]

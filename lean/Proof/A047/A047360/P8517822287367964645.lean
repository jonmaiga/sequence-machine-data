import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%7]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5` -/
theorem A047360.P8517822287367964645.correct : A047360.P8517822287367964645.Spec := by
  have hf0 : P8517822287367964645.f1 0 = 1 := by
    simpa [P8517822287367964645.f1] using
      (SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
        (fun n f1 => f1 (n - 3) % 7) (n := 0) (by decide))
  have hf1 : P8517822287367964645.f1 1 = 1 := by
    simpa [P8517822287367964645.f1] using
      (SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
        (fun n f1 => f1 (n - 3) % 7) (n := 1) (by decide))
  have hf2 : P8517822287367964645.f1 2 = 1 := by
    simpa [P8517822287367964645.f1] using
      (SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
        (fun n f1 => f1 (n - 3) % 7) (n := 2) (by decide))
  have hf3 : P8517822287367964645.f1 3 = 5 := by
    simpa [P8517822287367964645.f1] using
      (SequenceMachineLib.rec_of_lt ([1, 1, 1, 5] : List ℕ)
        (fun n f1 => f1 (n - 3) % 7) (n := 3) (by decide))
  have hf : ∀ n, P8517822287367964645.f1 n =
      (if n % 3 = 0 ∧ n ≠ 0 then 5 else 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3]
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([1, 1, 1, 5] : List ℕ).length ≤ n := by
          simp
          omega
        have hstep : P8517822287367964645.f1 n =
            P8517822287367964645.f1 (n - 3) % 7 := by
          have hrec := SequenceMachineLib.rec_of_le ([1, 1, 1, 5] : List ℕ)
            (fun n f1 => f1 (n - 3) % 7) (n := n) hlen
          unfold P8517822287367964645.f1
          rw [hrec]
          simp [show n - 3 < n by omega]
        rw [hstep, IH (n - 3) (by omega)]
        by_cases hc : n % 3 = 0 ∧ n ≠ 0
        · have hc' : (n - 3) % 3 = 0 ∧ n - 3 ≠ 0 := by omega
          rw [if_pos hc', if_pos hc]
        · have hc' : ¬((n - 3) % 3 = 0 ∧ n - 3 ≠ 0) := by omega
          rw [if_neg hc', if_neg hc]
  have hsum : ∀ n, P8517822287367964645.a n = 4 * (n / 3) + n + 1 := by
    intro n
    induction n with
    | zero => simp [P8517822287367964645.a, hf0]
    | succ n IH =>
      have hsucc : P8517822287367964645.a (n + 1) =
          P8517822287367964645.a n + P8517822287367964645.f1 (n + 1) := by
        simp [P8517822287367964645.a, Finset.sum_range_succ]
      rw [hsucc, IH, hf (n + 1)]
      by_cases hc : (n + 1) % 3 = 0 ∧ n + 1 ≠ 0
      · rw [if_pos hc]
        have hdiv : (n + 1) / 3 = n / 3 + 1 := by omega
        rw [hdiv]
        omega
      · rw [if_neg hc]
        have hdiv : (n + 1) / 3 = n / 3 := by omega
        rw [hdiv]
        omega
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    have hn_nat : n = 3 * (n / 3) + n % 3 := by omega
    have hn : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      exact_mod_cast hn_nat
    have hmodlt_nat : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hmodlt : ((n % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast hmodlt_nat
    have hmodge : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    have hz : (((n / 3 : ℕ) : ℤ) : ℚ) = ((n / 3 : ℕ) : ℚ) := Int.cast_natCast _
    rw [Int.floor_eq_iff, hz]
    constructor <;> linarith
  unfold P8517822287367964645.Spec
  intro n
  have hR : A047360 (n + 1) = 4 * ⌊(n : ℚ) / 3⌋ + (n : ℤ) + 1 := by
    simp only [A047360, P1163644791764173806.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel] <;> push_cast <;> ring
  rw [hR, hfloor n]
  exact_mod_cast hsum n

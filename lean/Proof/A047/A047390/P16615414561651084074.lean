import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[round(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2, a(3)=2` -/
theorem A047390.P16615414561651084074.correct : A047390.P16615414561651084074.Spec := by
  have hF0 : A047390.P16615414561651084074.f1 0 = 0 := by
    simp [A047390.P16615414561651084074.f1, SequenceMachineLib.rec_of_lt]
  have hF1 : A047390.P16615414561651084074.f1 1 = 3 := by
    simp [A047390.P16615414561651084074.f1, SequenceMachineLib.rec_of_lt]
  have hF2 : A047390.P16615414561651084074.f1 2 = 2 := by
    simp [A047390.P16615414561651084074.f1, SequenceMachineLib.rec_of_lt]
  have hF3 : A047390.P16615414561651084074.f1 3 = 2 := by
    simp [A047390.P16615414561651084074.f1, SequenceMachineLib.rec_of_lt]
  have hF : ∀ k : ℕ, A047390.P16615414561651084074.f1 k =
      if k = 0 then 0 else if k % 3 = 1 then 3 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [hF0]
          norm_num
        · rw [hF1]
          norm_num
        · rw [hF2]
          norm_num
        · rw [hF3]
          norm_num
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([0, 3, 2, 2] : List ℕ).length ≤ k := by simpa using hk4
        have hlt : k - 3 < k := by omega
        have hrec := SequenceMachineLib.rec_of_le ([0, 3, 2, 2] : List ℕ)
          (fun n f1 => f1 (n - 3)) hlen
        have hL : A047390.P16615414561651084074.f1 k =
            A047390.P16615414561651084074.f1 (k - 3) := by
          simpa [A047390.P16615414561651084074.f1, hlt] using hrec
        have ih' := ih (k - 3) hlt
        have hne : k ≠ 0 := by omega
        have hne3 : k - 3 ≠ 0 := by omega
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hL, ih', if_neg hne3, if_neg hne, hmod]
  have key : ∀ n : ℕ, (A047390.P16615414561651084074.a n : ℤ) =
      2 * (n : ℤ) + ⌈(n : ℚ) / 3⌉ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · norm_num [A047390.P16615414561651084074.a,
            SequenceMachineLib.memo_apply, Finset.sum_range_succ, hF0]
        · norm_num [A047390.P16615414561651084074.a,
            SequenceMachineLib.memo_apply, Finset.sum_range_succ, hF0, hF1]
        · norm_num [A047390.P16615414561651084074.a,
            SequenceMachineLib.memo_apply, Finset.sum_range_succ, hF0, hF1, hF2]
      · have hn3 : 3 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ih' := ih m (by omega)
        have hsum : A047390.P16615414561651084074.a (m + 3) =
            A047390.P16615414561651084074.a m +
              A047390.P16615414561651084074.f1 (m + 1) +
              A047390.P16615414561651084074.f1 (m + 2) +
              A047390.P16615414561651084074.f1 (m + 3) := by
          simp only [A047390.P16615414561651084074.a, SequenceMachineLib.memo_apply]
          have step3 : (∑ j ∈ Finset.range (m + 3 + 1),
                A047390.P16615414561651084074.f1 j) =
              (∑ j ∈ Finset.range (m + 3),
                A047390.P16615414561651084074.f1 j) +
                A047390.P16615414561651084074.f1 (m + 3) :=
            Finset.sum_range_succ _ _
          have step2 : (∑ j ∈ Finset.range (m + 3),
                A047390.P16615414561651084074.f1 j) =
              (∑ j ∈ Finset.range (m + 2),
                A047390.P16615414561651084074.f1 j) +
                A047390.P16615414561651084074.f1 (m + 2) :=
            Finset.sum_range_succ _ _
          have step1 : (∑ j ∈ Finset.range (m + 2),
                A047390.P16615414561651084074.f1 j) =
              (∑ j ∈ Finset.range (m + 1),
                A047390.P16615414561651084074.f1 j) +
                A047390.P16615414561651084074.f1 (m + 1) :=
            Finset.sum_range_succ _ _
          rw [step3, step2, step1]
        have hthree : A047390.P16615414561651084074.f1 (m + 1) +
            A047390.P16615414561651084074.f1 (m + 2) +
            A047390.P16615414561651084074.f1 (m + 3) = 7 := by
          rw [hF (m + 1), hF (m + 2), hF (m + 3)]
          have z1 : ¬ (m + 1 = 0) := by omega
          have z2 : ¬ (m + 2 = 0) := by omega
          have z3 : ¬ (m + 3 = 0) := by omega
          rw [if_neg z1, if_neg z2, if_neg z3]
          split_ifs <;> omega
        have hthreeZ : (A047390.P16615414561651084074.f1 (m + 1) : ℤ) +
            (A047390.P16615414561651084074.f1 (m + 2) : ℤ) +
            (A047390.P16615414561651084074.f1 (m + 3) : ℤ) = 7 := by
          exact_mod_cast hthree
        have hcast : (A047390.P16615414561651084074.a (m + 3) : ℤ) =
            (A047390.P16615414561651084074.a m : ℤ) + 7 := by
          rw [hsum]
          push_cast
          linear_combination hthreeZ
        have hceil : ⌈((m + 3 : ℕ) : ℚ) / 3⌉ = ⌈(m : ℚ) / 3⌉ + 1 := by
          have e : (((m + 3 : ℕ) : ℚ) / 3) = (m : ℚ) / 3 + 1 := by
            push_cast
            ring
          rw [e, Int.ceil_add_one]
        rw [hcast, ih', hceil]
        push_cast
        ring
  intro n
  simpa [A047390, A047390.P16633236360033250436.a] using key n

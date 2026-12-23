import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, A118517(n+1))]` -/
theorem A047321.P8273769782272092203.correct : A047321.P8273769782272092203.Spec := by
  have og0 : SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have og1 : SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [og0]
    decide
  have og2 : SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] 2 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [og0, og1]
    decide
  have og3 : SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] 3 = 10 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [og0, og1, og2]
    decide
  have hg1 : ([1, 0, 0, -1] : List ℤ).getD 1 0 = 0 := by decide
  have hg2 : ([1, 0, 0, -1] : List ℤ).getD 2 0 = 0 := by decide
  have hg3 : ([1, 0, 0, -1] : List ℤ).getD 3 0 = -1 := by decide
  have hCrec : ∀ n : ℕ, 4 ≤ n →
      A118517.P13929579625912495407.a n =
        A118517.P13929579625912495407.a (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [1, 4, 7, 9] [1, 0, 0, -1] n
      (by have e : ([1, 4, 7, 9] : List ℤ).length = 4 := rfl; omega)
      (by have e : ([1, 0, 0, -1] : List ℤ).length = 4 := rfl; omega)
    show SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] n =
      SequenceMachineLib.ogf [1, 4, 7, 9] [1, 0, 0, -1] (n - 3)
    simpa [Finset.sum_range_succ, hg1, hg2, hg3] using h
  have hC0 : A118517.P13929579625912495407.a 0 = 1 := og0
  have hC1 : A118517.P13929579625912495407.a 1 = 4 := og1
  have hC2 : A118517.P13929579625912495407.a 2 = 7 := og2
  have hC3 : A118517.P13929579625912495407.a 3 = 10 := og3
  have hf_eq : ∀ j : ℕ, P8273769782272092203.f1 j =
      Int.gcd 4 (A118517.P13929579625912495407.a j) := by
    intro j
    simp only [P8273769782272092203.f1, SequenceMachineLib.memo_apply,
      A118517, Nat.add_sub_cancel]
  have hf0 : P8273769782272092203.f1 0 = 1 := by
    rw [hf_eq, hC0]
    decide
  have hf1 : P8273769782272092203.f1 1 = 4 := by
    rw [hf_eq, hC1]
    decide
  have hf2 : P8273769782272092203.f1 2 = 1 := by
    rw [hf_eq, hC2]
    decide
  have hf3 : P8273769782272092203.f1 3 = 2 := by
    rw [hf_eq, hC3]
    decide
  have hf_per : ∀ n : ℕ, 4 ≤ n →
      P8273769782272092203.f1 n = P8273769782272092203.f1 (n - 3) := by
    intro n hn
    rw [hf_eq n, hf_eq (n - 3), hCrec n hn]
  have hB0 : A047321.P4063445747886517755.a 0 = 1 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (n := 0)
      (by have e : ([1, 5, 6, 8] : List ℤ).length = 4 := rfl; omega)]
    rfl
  have hB1 : A047321.P4063445747886517755.a 1 = 5 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (n := 1)
      (by have e : ([1, 5, 6, 8] : List ℤ).length = 4 := rfl; omega)]
    rfl
  have hB2 : A047321.P4063445747886517755.a 2 = 6 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (n := 2)
      (by have e : ([1, 5, 6, 8] : List ℤ).length = 4 := rfl; omega)]
    rfl
  have hB3 : A047321.P4063445747886517755.a 3 = 8 := by
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_lt _ _ (n := 3)
      (by have e : ([1, 5, 6, 8] : List ℤ).length = 4 := rfl; omega)]
    rfl
  have hBrec : ∀ n : ℕ, 4 ≤ n →
      A047321.P4063445747886517755.a n =
        A047321.P4063445747886517755.a (n - 1) +
          A047321.P4063445747886517755.a (n - 3) -
          A047321.P4063445747886517755.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    unfold A047321.P4063445747886517755.a
    rw [SequenceMachineLib.rec_of_le _ _
      (by have e : ([1, 5, 6, 8] : List ℤ).length = 4 := rfl; omega)]
    simp [h1, h3, h4]
  have ha_succ : ∀ m : ℕ, P8273769782272092203.a (m + 1) =
      P8273769782272092203.a m + P8273769782272092203.f1 (m + 1) := by
    intro m
    simp only [P8273769782272092203.a, SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have ha0 : P8273769782272092203.a 0 = 1 := by
    simp only [P8273769782272092203.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0]
  have ha1 : P8273769782272092203.a 1 = 5 := by
    simpa [ha0, hf1] using ha_succ 0
  have ha2 : P8273769782272092203.a 2 = 6 := by
    simpa [ha1, hf2] using ha_succ 1
  have ha3 : P8273769782272092203.a 3 = 8 := by
    simpa [ha2, hf3] using ha_succ 2
  have hSstep : ∀ n : ℕ, 1 ≤ n →
      (P8273769782272092203.a n : ℤ) =
        (P8273769782272092203.a (n - 1) : ℤ) +
          (P8273769782272092203.f1 n : ℤ) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [ha_succ m]
    push_cast
    ring
  have key : ∀ n : ℕ, (P8273769782272092203.a n : ℤ) =
      A047321.P4063445747886517755.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 4 ≤ n
      · have e1 := ih (n - 1) (by omega)
        have e3 := ih (n - 3) (by omega)
        have e4 := ih (n - 4) (by omega)
        have hs_n := hSstep n (by omega)
        have hs_3 := hSstep (n - 3) (by omega)
        have hs3' : (P8273769782272092203.a (n - 3) : ℤ) =
            (P8273769782272092203.a (n - 4) : ℤ) +
              (P8273769782272092203.f1 (n - 3) : ℤ) := hs_3
        have hper := hf_per n hn
        have hperZ : (P8273769782272092203.f1 n : ℤ) =
            (P8273769782272092203.f1 (n - 3) : ℤ) := by exact_mod_cast hper
        rw [hBrec n hn, ← e1, ← e3, ← e4]
        linarith [hs_n, hs3', hperZ]
      · have hn4 : n < 4 := by omega
        interval_cases n <;>
          simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
  intro n
  simpa only [A047321, Nat.add_sub_cancel] using key n

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A007318(a(n-4))²]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=1` -/
theorem A047312.P15506118278254647639.correct : A047312.P15506118278254647639.Spec := by
  have hsqrt1 : Nat.sqrt 1 = 1 := by
    apply Nat.le_antisymm
    · by_contra h
      push_neg at h
      have hle := Nat.sqrt_le 1
      have h4 : 2 * 2 ≤ Nat.sqrt 1 * Nat.sqrt 1 := Nat.mul_le_mul h h
      omega
    · exact Nat.le_sqrt.mpr (by norm_num)
  have hsqrt9 : Nat.sqrt 9 = 3 := by
    apply Nat.le_antisymm
    · by_contra h
      push_neg at h
      have hle := Nat.sqrt_le 9
      have h16 : 4 * 4 ≤ Nat.sqrt 9 * Nat.sqrt 9 := Nat.mul_le_mul h h
      omega
    · exact Nat.le_sqrt.mpr (by norm_num)
  have hsqrt33 : Nat.sqrt 33 = 5 := by
    apply Nat.le_antisymm
    · by_contra h
      push_neg at h
      have hle := Nat.sqrt_le 33
      have h36 : 6 * 6 ≤ Nat.sqrt 33 * Nat.sqrt 33 := Nat.mul_le_mul h h
      omega
    · exact Nat.le_sqrt.mpr (by norm_num)
  have hrow0 : SequenceMachineLib.triRow 0 = 0 := by
    simp only [SequenceMachineLib.triRow]
    show (Nat.sqrt 1 - 1) / 2 = 0
    rw [hsqrt1]
  have hcol0 : SequenceMachineLib.triCol 0 = 0 := by
    simp only [SequenceMachineLib.triCol]
    rw [hrow0]
  have hrow1 : SequenceMachineLib.triRow 1 = 1 := by
    simp only [SequenceMachineLib.triRow]
    show (Nat.sqrt 9 - 1) / 2 = 1
    rw [hsqrt9]
  have hcol1 : SequenceMachineLib.triCol 1 = 0 := by
    simp only [SequenceMachineLib.triCol]
    rw [hrow1]
  have hrow4 : SequenceMachineLib.triRow 4 = 2 := by
    simp only [SequenceMachineLib.triRow]
    show (Nat.sqrt 33 - 1) / 2 = 2
    rw [hsqrt33]
  have hcol4 : SequenceMachineLib.triCol 4 = 1 := by
    simp only [SequenceMachineLib.triCol]
    rw [hrow4]
  have hA0 : A007318 0 = 1 := by
    simp only [A007318, A007318.P11755526479805562006.a,
      SequenceMachineLib.memo_apply, hrow0, hcol0]
    first
      | norm_num
      | decide
  have hA1 : A007318 1 = 1 := by
    simp only [A007318, A007318.P11755526479805562006.a,
      SequenceMachineLib.memo_apply, hrow1, hcol1]
    first
      | norm_num
      | decide
  have hA4 : A007318 4 = 2 := by
    simp only [A007318, A007318.P11755526479805562006.a,
      SequenceMachineLib.memo_apply, hrow4, hcol4]
    first
      | norm_num
      | decide
  have hf0 : A047312.P15506118278254647639.f1 0 = 0 := by
    have hlt : 0 < ([0, 4, 1, 1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℤ)
      (fun n f1 => A007318 (f1 (n - 4)).toNat ^ 2) hlt
    simpa [A047312.P15506118278254647639.f1] using h
  have hf1 : A047312.P15506118278254647639.f1 1 = 4 := by
    have hlt : 1 < ([0, 4, 1, 1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℤ)
      (fun n f1 => A007318 (f1 (n - 4)).toNat ^ 2) hlt
    simpa [A047312.P15506118278254647639.f1] using h
  have hf2 : A047312.P15506118278254647639.f1 2 = 1 := by
    have hlt : 2 < ([0, 4, 1, 1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℤ)
      (fun n f1 => A007318 (f1 (n - 4)).toNat ^ 2) hlt
    simpa [A047312.P15506118278254647639.f1] using h
  have hf3 : A047312.P15506118278254647639.f1 3 = 1 := by
    have hlt : 3 < ([0, 4, 1, 1] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℤ)
      (fun n f1 => A007318 (f1 (n - 4)).toNat ^ 2) hlt
    simpa [A047312.P15506118278254647639.f1] using h
  have hB0 : A047312.P2553062006577992457.a 0 = 0 := by
    have hlt : 0 < ([0, 4, 5, 6, 7] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlt
    simpa [A047312.P2553062006577992457.a] using h
  have hB1 : A047312.P2553062006577992457.a 1 = 4 := by
    have hlt : 1 < ([0, 4, 5, 6, 7] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlt
    simpa [A047312.P2553062006577992457.a] using h
  have hB2 : A047312.P2553062006577992457.a 2 = 5 := by
    have hlt : 2 < ([0, 4, 5, 6, 7] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlt
    simpa [A047312.P2553062006577992457.a] using h
  have hB3 : A047312.P2553062006577992457.a 3 = 6 := by
    have hlt : 3 < ([0, 4, 5, 6, 7] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlt
    simpa [A047312.P2553062006577992457.a] using h
  have hB4 : A047312.P2553062006577992457.a 4 = 7 := by
    have hlt : 4 < ([0, 4, 5, 6, 7] : List ℤ).length := by simp
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hlt
    simpa [A047312.P2553062006577992457.a] using h
  have hf_rec : ∀ n, 4 ≤ n →
      A047312.P15506118278254647639.f1 n =
        (A007318 (A047312.P15506118278254647639.f1 (n - 4)).toNat) ^ 2 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 1, 1] : List ℤ)
      (fun n f1 => A007318 (f1 (n - 4)).toNat ^ 2) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [A047312.P15506118278254647639.f1, hlt] using h
  have hB_rec : ∀ n, 5 ≤ n →
      A047312.P2553062006577992457.a n =
        A047312.P2553062006577992457.a (n - 1) +
          A047312.P2553062006577992457.a (n - 4) -
          A047312.P2553062006577992457.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [A047312.P2553062006577992457.a, h1, h4, h5] using h
  have hf4 : A047312.P15506118278254647639.f1 4 = 1 := by
    rw [hf_rec 4 (by norm_num)]
    simp [hf0, hA0]
  have hSstep : ∀ m, 1 ≤ m →
      A047312.P15506118278254647639.a m =
        A047312.P15506118278254647639.a (m - 1) +
          A047312.P15506118278254647639.f1 m := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [A047312.P15506118278254647639.a, Finset.sum_range_succ]
  have hS0 : A047312.P15506118278254647639.a 0 = 0 := by
    simp [A047312.P15506118278254647639.a, hf0]
  have hS1 : A047312.P15506118278254647639.a 1 = 4 := by
    simpa [hS0, hf1] using hSstep 1 (by norm_num)
  have hS2 : A047312.P15506118278254647639.a 2 = 5 := by
    simpa [hS1, hf2] using hSstep 2 (by norm_num)
  have hS3 : A047312.P15506118278254647639.a 3 = 6 := by
    simpa [hS2, hf3] using hSstep 3 (by norm_num)
  have hS4 : A047312.P15506118278254647639.a 4 = 7 := by
    simpa [hS3, hf4] using hSstep 4 (by norm_num)
  have key : ∀ n,
      A047312.P15506118278254647639.a n =
        A047312.P2553062006577992457.a n ∧
      (1 ≤ n → A047312.P15506118278254647639.f1 n = 1 ∨
        A047312.P15506118278254647639.f1 n = 4) ∧
      (5 ≤ n → A047312.P15506118278254647639.f1 n =
        A047312.P15506118278254647639.f1 (n - 4)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : 5 ≤ n
      · have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have heq1 : A047312.P15506118278254647639.a (n - 1) =
            A047312.P2553062006577992457.a (n - 1) := ih1.1
        have heq4 : A047312.P15506118278254647639.a (n - 4) =
            A047312.P2553062006577992457.a (n - 4) := ih4.1
        have heq5 : A047312.P15506118278254647639.a (n - 5) =
            A047312.P2553062006577992457.a (n - 5) := ih5.1
        have hf4val : A047312.P15506118278254647639.f1 (n - 4) = 1 ∨
            A047312.P15506118278254647639.f1 (n - 4) = 4 :=
          ih4.2.1 (by omega)
        have hfn_eq : A047312.P15506118278254647639.f1 n =
            A047312.P15506118278254647639.f1 (n - 4) := by
          rw [hf_rec n (by omega)]
          rcases hf4val with hval | hval
          · rw [hval]
            simp [hA1]
          · rw [hval]
            simp [hA4]
        have hfn_val : A047312.P15506118278254647639.f1 n = 1 ∨
            A047312.P15506118278254647639.f1 n = 4 := by
          rw [hfn_eq]
          exact hf4val
        have hSn := hSstep n (by omega)
        have hS4step := hSstep (n - 4) (by omega)
        have hsub : n - 4 - 1 = n - 5 := by omega
        rw [hsub] at hS4step
        have hBn := hB_rec n hn5
        refine ⟨?_, fun _ => hfn_val, fun _ => hfn_eq⟩
        omega
      · have hnlt : n < 5 := by omega
        interval_cases n <;>
          simp [hS0, hS1, hS2, hS3, hS4, hB0, hB1, hB2, hB3, hB4,
            hf0, hf1, hf2, hf3, hf4]
  intro n
  exact (key n).1

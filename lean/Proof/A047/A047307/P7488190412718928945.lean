import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-1)]` with `a(0)=3, a(1)=1, a(2)=1, a(3)=1, a(4)=4` -/
theorem A047307.P7488190412718928945.correct : A047307.P7488190412718928945.Spec := by
  have hf : ∀ k : ℕ, P7488190412718928945.f1 k = if k = 0 then 3 else if k % 4 = 0 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk5 : k < 5
      · interval_cases k
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 0) (by simp)
          simpa [P7488190412718928945.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 1) (by simp)
          simpa [P7488190412718928945.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 2) (by simp)
          simpa [P7488190412718928945.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 3) (by simp)
          simpa [P7488190412718928945.f1] using h
        · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4) (by simp)
          simpa [P7488190412718928945.f1] using h
      · have hk : 5 ≤ k := by omega
        have hlen5 : ([3, 1, 1, 1, 4] : List ℕ).length = 5 := rfl
        have hlen : ([3, 1, 1, 1, 4] : List ℕ).length ≤ k := by omega
        have hrec : P7488190412718928945.f1 k = P7488190412718928945.f1 (k - 4) ^ P7488190412718928945.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [3, 1, 1, 1, 4] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := k) hlen
          have h1 : k - 4 < k := by omega
          have h2 : k - 1 < k := by omega
          simpa [P7488190412718928945.f1, h1, h2] using h
        have e1 := IH (k - 4) (by omega)
        have e2 := IH (k - 1) (by omega)
        rw [hrec, e1, e2]
        by_cases hm : k % 4 = 0
        · have hm4 : (k - 4) % 4 = 0 := by omega
          have hm1 : (k - 1) % 4 ≠ 0 := by omega
          have hne : k ≠ 0 := by omega
          have hne4 : k - 4 ≠ 0 := by omega
          have hne1 : k - 1 ≠ 0 := by omega
          simp [hm, hm4, hm1, hne, hne4, hne1]
        · have hm4 : (k - 4) % 4 ≠ 0 := by omega
          have hne : k ≠ 0 := by omega
          have hne4 : k - 4 ≠ 0 := by omega
          simp [hm, hm4, hne, hne4]
  have hf0 : P7488190412718928945.f1 0 = 3 := by simpa using hf 0
  have hf1 : P7488190412718928945.f1 1 = 1 := by simpa using hf 1
  have hf2 : P7488190412718928945.f1 2 = 1 := by simpa using hf 2
  have hf3 : P7488190412718928945.f1 3 = 1 := by simpa using hf 3
  have hf4 : P7488190412718928945.f1 4 = 4 := by simpa using hf 4
  have hg0 : A047307.P8705197779479072649.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hg1 : A047307.P8705197779479072649.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hg2 : A047307.P8705197779479072649.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hg3 : A047307.P8705197779479072649.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hg4 : A047307.P8705197779479072649.a 4 = 10 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047307.P8705197779479072649.a] using h
  have hstep : ∀ m : ℕ, 1 ≤ m → P7488190412718928945.a m = P7488190412718928945.a (m - 1) + P7488190412718928945.f1 m := by
    intro m hm
    have hm' : m - 1 + 1 = m := by omega
    simp only [A047307.P7488190412718928945.a, SequenceMachineLib.memo_apply]
    rw [hm']
    exact Finset.sum_range_succ _ _
  have key : ∀ n : ℕ, (P7488190412718928945.a n : ℤ) = A047307.P8705197779479072649.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn5 : n < 5
      · interval_cases n <;> simp [A047307.P7488190412718928945.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hg0, hg1, hg2, hg3, hg4]
      · have hn : 5 ≤ n := by omega
        have hlen5 : ([3, 4, 5, 6, 10] : List ℤ).length = 5 := rfl
        have hlen : ([3, 4, 5, 6, 10] : List ℤ).length ≤ n := by omega
        have hrecg : A047307.P8705197779479072649.a n = A047307.P8705197779479072649.a (n - 1) + A047307.P8705197779479072649.a (n - 4) - A047307.P8705197779479072649.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [3, 4, 5, 6, 10] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
          have h1 : n - 1 < n := by omega
          have h4 : n - 4 < n := by omega
          have h5 : n - 5 < n := by omega
          simpa [A047307.P8705197779479072649.a, h1, h4, h5] using h
        have hfn : P7488190412718928945.f1 n = P7488190412718928945.f1 (n - 4) := by
          rw [hf n, hf (n - 4)]
          have hmod : (n - 4) % 4 = n % 4 := by omega
          have hn0 : n ≠ 0 := by omega
          have hn40 : n - 4 ≠ 0 := by omega
          simp [hn0, hn40, hmod]
        have IH1 := IH (n - 1) (by omega)
        have IH4 := IH (n - 4) (by omega)
        have IH5 := IH (n - 5) (by omega)
        have hstepn := hstep n (by omega)
        have hstepn4raw := hstep (n - 4) (by omega)
        have e45 : n - 4 - 1 = n - 5 := by omega
        rw [e45] at hstepn4raw
        have hstepn_int : (P7488190412718928945.a n : ℤ) = (P7488190412718928945.a (n - 1) : ℤ) + (P7488190412718928945.f1 n : ℤ) := by exact_mod_cast hstepn
        have hstepn4_int : (P7488190412718928945.a (n - 4) : ℤ) = (P7488190412718928945.a (n - 5) : ℤ) + (P7488190412718928945.f1 (n - 4) : ℤ) := by exact_mod_cast hstepn4raw
        rw [hrecg, ← IH1, ← IH4, ← IH5, hstepn_int, hstepn4_int, hfn]
        ring
  intro n
  have hn_eq := key n
  simpa [A047307] using hn_eq

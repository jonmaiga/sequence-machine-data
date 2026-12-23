import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=5, a(3)=1` -/
theorem A047275.P17535157076402503902.correct : A047275.P17535157076402503902.Spec := by
  have hf : ∀ k : ℕ, P17535157076402503902.f1 k = if k = 0 then 0 else if k % 3 = 2 then 5 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · have hlen : k < ([0, 1, 5, 1] : List ℕ).length := by simpa using hk
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 5, 1] (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := k) hlen
        interval_cases k <;> simpa [P17535157076402503902.f1] using h
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([0, 1, 5, 1] : List ℕ).length ≤ k := by simpa using hk4
        have hlt3 : k - 3 < k := by omega
        have hlt1 : k - 1 < k := by omega
        have hstep : P17535157076402503902.f1 k = P17535157076402503902.f1 (k - 3) ^ P17535157076402503902.f1 (k - 1) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 5, 1] (fun n f1 => f1 (n - 3) ^ f1 (n - 1)) (n := k) hlen
          simpa [P17535157076402503902.f1, hlt3, hlt1] using h
        rw [hstep, IH (k - 3) (by omega), IH (k - 1) (by omega)]
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        have hk10 : k - 1 ≠ 0 := by omega
        rcases hmod with hm | hm | hm
        · have h1 : (k - 3) % 3 = 0 := by omega
          have h2 : (k - 1) % 3 = 2 := by omega
          simp [hm, h1, h2, hk0, hk30, hk10]
        · have h1 : (k - 3) % 3 = 1 := by omega
          have h2 : (k - 1) % 3 = 0 := by omega
          simp [hm, h1, h2, hk0, hk30, hk10]
        · have h1 : (k - 3) % 3 = 2 := by omega
          have h2 : (k - 1) % 3 = 1 := by omega
          simp [hm, h1, h2, hk0, hk30, hk10]
  have hstepS : ∀ m : ℕ, 1 ≤ m →
      ((∑ j ∈ Finset.range (m + 1), P17535157076402503902.f1 j) : ℤ) =
        ((∑ j ∈ Finset.range ((m - 1) + 1), P17535157076402503902.f1 j) : ℤ) + (P17535157076402503902.f1 m : ℤ) := by
    intro m hm
    have e : (m - 1) + 1 = m := by omega
    simp [e, Finset.sum_range_succ]
  have hSB : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1), P17535157076402503902.f1 j) : ℤ) = P5945346147382635457.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · have hlen : n < ([0, 1, 6, 7] : List ℤ).length := by simpa using hn
        have hB := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
        interval_cases n <;> simpa [P5945346147382635457.a, Finset.sum_range_succ, hf] using hB.symm
      · have hn4 : 4 ≤ n := by omega
        have hlen : ([0, 1, 6, 7] : List ℤ).length ≤ n := by simpa using hn4
        have hlt1 : n - 1 < n := by omega
        have hlt3 : n - 3 < n := by omega
        have hlt4 : n - 4 < n := by omega
        have hBstep : P5945346147382635457.a n = P5945346147382635457.a (n - 1) + P5945346147382635457.a (n - 3) - P5945346147382635457.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) hlen
          simpa [P5945346147382635457.a, hlt1, hlt3, hlt4] using h
        have hper : P17535157076402503902.f1 n = P17535157076402503902.f1 (n - 3) := by
          have hn0 : n ≠ 0 := by omega
          have hn30 : n - 3 ≠ 0 := by omega
          have hmodEq : (n - 3) % 3 = n % 3 := by omega
          simp [hf, hn0, hn30, hmodEq]
        have hperZ : (P17535157076402503902.f1 n : ℤ) = (P17535157076402503902.f1 (n - 3) : ℤ) := by rw [hper]
        have hsn := hstepS n (by omega)
        have hs3 := hstepS (n - 3) (by omega)
        have e43 : (n - 3 - 1) + 1 = (n - 4) + 1 := by omega
        rw [e43] at hs3
        have h1 := IH (n - 1) (by omega)
        have h3 := IH (n - 3) (by omega)
        have h4 := IH (n - 4) (by omega)
        linarith
  intro n
  simpa [P17535157076402503902.a, A047275, SequenceMachineLib.memo_apply] using hSB n

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{d}[n, C(3, #+1)]]` -/
theorem A047355.P7830886701326879063.correct : A047355.P7830886701326879063.Spec := by
  have hf1def : ∀ k : ℕ, P7830886701326879063.f1 k =
      ∑ d ∈ Nat.divisors k, Nat.choose 3 (d + 1) := by
    intro k
    simp [P7830886701326879063.f1, P7830886701326879063.f2]
  have hf1zero : P7830886701326879063.f1 0 = 0 := by
    rw [hf1def 0]
    simp [Nat.divisors_zero]
  have hf1pos : ∀ k : ℕ, k ≠ 0 →
      P7830886701326879063.f1 k = 3 + (if 2 ∣ k then 1 else 0) := by
    intro k hk
    rw [hf1def k]
    have hkpos : 0 < k := by omega
    have hterm : ∀ d ∈ Nat.divisors k, Nat.choose 3 (d + 1) =
        (if d = 1 then 3 else 0) + (if d = 2 then 1 else 0) := by
      intro d hd
      have hdvd : d ∣ k := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hkpos
      by_cases h1 : d = 1
      · subst h1
        norm_num
      · by_cases h2 : d = 2
        · subst h2
          norm_num
        · have hcho : Nat.choose 3 (d + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [hcho, h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1mem : 1 ∈ Nat.divisors k :=
      Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
    by_cases h2d : 2 ∣ k
    · have h2mem : 2 ∈ Nat.divisors k :=
        Nat.mem_divisors.mpr ⟨h2d, hk⟩
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq', h1mem, h2mem, h2d]
    · have h2mem : 2 ∉ Nat.divisors k := by
        simp [Nat.mem_divisors, hk, h2d]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq', h1mem, h2mem, h2d]
  have haform : ∀ n : ℕ, P7830886701326879063.a n = 3 * n + n / 2 := by
    intro n
    induction n with
    | zero =>
      simp [P7830886701326879063.a, hf1zero]
    | succ n ih =>
      have hsucc : P7830886701326879063.a (n + 1) =
          P7830886701326879063.a n + P7830886701326879063.f1 (n + 1) := by
        have h1 : P7830886701326879063.a (n + 1) =
            ∑ j ∈ Finset.range (n + 1 + 1), P7830886701326879063.f1 j := by
          simp [P7830886701326879063.a]
        have h2 : P7830886701326879063.a n =
            ∑ j ∈ Finset.range (n + 1), P7830886701326879063.f1 j := by
          simp [P7830886701326879063.a]
        rw [h1, h2, Finset.sum_range_succ]
      rw [hsucc, ih, hf1pos (n + 1) (by omega)]
      by_cases hpar : 2 ∣ n + 1
      · rw [if_pos hpar]
        omega
      · rw [if_neg hpar]
        omega
  have hB0 : P9536349142779926897.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3]
      (fun n a => a (n - 2) + 7)
      (show (0 : ℕ) < ([0, 3] : List ℕ).length by simp)
    simpa [P9536349142779926897.a] using h
  have hB1 : P9536349142779926897.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3]
      (fun n a => a (n - 2) + 7)
      (show (1 : ℕ) < ([0, 3] : List ℕ).length by simp)
    simpa [P9536349142779926897.a] using h
  have hBstep : ∀ n : ℕ, 2 ≤ n →
      P9536349142779926897.a n = P9536349142779926897.a (n - 2) + 7 := by
    intro n hn
    have hlen : ([0, 3] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 3]
      (fun n a => a (n - 2) + 7) hlen
    have hlt : n - 2 < n := by omega
    simpa [P9536349142779926897.a, hlt] using h
  have hBform : ∀ n : ℕ, P9536349142779926897.a n = 3 * n + n / 2 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases h0 : n = 0
    · subst h0
      rw [hB0]
    · by_cases h1 : n = 1
      · subst h1
        rw [hB1]
      · have hn2 : 2 ≤ n := by omega
        rw [hBstep n hn2, ih (n - 2) (by omega)]
        omega
  intro n
  have hEq : P7830886701326879063.a n = P9536349142779926897.a n := by
    rw [haform n, hBform n]
  simp [A047355, hEq]

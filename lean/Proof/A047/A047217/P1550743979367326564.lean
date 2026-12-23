import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047217.P1550743979367326564.correct : A047217.P1550743979367326564.Spec := by
  intro n
  have hf0 : P1550743979367326564.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 1, 1, 3] : List ℕ).length := by
      show (0 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 0) hlen
    simpa [P1550743979367326564.f1] using h
  have hf1 : P1550743979367326564.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([0, 1, 1, 3] : List ℕ).length := by
      show (1 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 1) hlen
    simpa [P1550743979367326564.f1] using h
  have hf2 : P1550743979367326564.f1 2 = 1 := by
    have hlen : (2 : ℕ) < ([0, 1, 1, 3] : List ℕ).length := by
      show (2 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 2) hlen
    simpa [P1550743979367326564.f1] using h
  have hf3s : P1550743979367326564.f1 3 = 3 := by
    have hlen : (3 : ℕ) < ([0, 1, 1, 3] : List ℕ).length := by
      show (3 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 3) hlen
    simpa [P1550743979367326564.f1] using h
  have hfstep : ∀ k : ℕ, 4 ≤ k → P1550743979367326564.f1 k = P1550743979367326564.f1 (k - 3) := by
    intro k hk
    have hlen : ([0, 1, 1, 3] : List ℕ).length ≤ k := by
      show (4 : ℕ) ≤ k
      exact hk
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := k) hlen
    have hlt : k - 3 < k := by omega
    simpa [P1550743979367326564.f1, hlt] using h
  have hf3 : ∀ m : ℕ, P1550743979367326564.f1 (3 * m + 1) = 1 ∧
      P1550743979367326564.f1 (3 * m + 2) = 1 ∧
      P1550743979367326564.f1 (3 * m + 3) = 3 := by
    intro m
    induction m with
    | zero =>
      exact ⟨hf1, hf2, hf3s⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have step1 : P1550743979367326564.f1 (3 * (m + 1) + 1) = 1 := by
        have hs := hfstep (3 * (m + 1) + 1) (by omega)
        have heq : 3 * (m + 1) + 1 - 3 = 3 * m + 1 := by omega
        rw [heq] at hs
        rw [hs, h1]
      have step2 : P1550743979367326564.f1 (3 * (m + 1) + 2) = 1 := by
        have hs := hfstep (3 * (m + 1) + 2) (by omega)
        have heq : 3 * (m + 1) + 2 - 3 = 3 * m + 2 := by omega
        rw [heq] at hs
        rw [hs, h2]
      have step3 : P1550743979367326564.f1 (3 * (m + 1) + 3) = 3 := by
        have hs := hfstep (3 * (m + 1) + 3) (by omega)
        have heq : 3 * (m + 1) + 3 - 3 = 3 * m + 3 := by omega
        rw [heq] at hs
        rw [hs, h3]
      exact ⟨step1, step2, step3⟩
  have hs3 : ∀ m : ℕ,
      (∑ j ∈ Finset.range (3 * m + 1), P1550743979367326564.f1 j = 5 * m) ∧
      (∑ j ∈ Finset.range (3 * m + 2), P1550743979367326564.f1 j = 5 * m + 1) ∧
      (∑ j ∈ Finset.range (3 * m + 3), P1550743979367326564.f1 j = 5 * m + 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hA : ∑ j ∈ Finset.range (3 * (m + 1) + 1), P1550743979367326564.f1 j = 5 * (m + 1) := by
        have e : 3 * (m + 1) + 1 = (3 * m + 3) + 1 := by ring
        rw [e, Finset.sum_range_succ, h3, (hf3 m).2.2]
        ring
      have hB : ∑ j ∈ Finset.range (3 * (m + 1) + 2), P1550743979367326564.f1 j = 5 * (m + 1) + 1 := by
        have e : 3 * (m + 1) + 2 = (3 * (m + 1) + 1) + 1 := by ring
        rw [e, Finset.sum_range_succ, hA, (hf3 (m + 1)).1]
      have hC : ∑ j ∈ Finset.range (3 * (m + 1) + 3), P1550743979367326564.f1 j = 5 * (m + 1) + 2 := by
        have e : 3 * (m + 1) + 3 = (3 * (m + 1) + 2) + 1 := by ring
        rw [e, Finset.sum_range_succ, hB, (hf3 (m + 1)).2.1]
      exact ⟨hA, hB, hC⟩
  have hs : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), P1550743979367326564.f1 j = m + 2 * (m / 3) := by
    intro m
    have hdecomp : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hmod : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hr | hr | hr
    · have hn : m = 3 * (m / 3) := by omega
      have hsum : ∑ j ∈ Finset.range (m + 1), P1550743979367326564.f1 j = 5 * (m / 3) := by
        rw [show m + 1 = 3 * (m / 3) + 1 by omega]
        exact (hs3 (m / 3)).1
      rw [hsum]
      omega
    · have hn : m = 3 * (m / 3) + 1 := by omega
      have hsum : ∑ j ∈ Finset.range (m + 1), P1550743979367326564.f1 j = 5 * (m / 3) + 1 := by
        rw [show m + 1 = 3 * (m / 3) + 2 by omega]
        exact (hs3 (m / 3)).2.1
      rw [hsum]
      omega
    · have hn : m = 3 * (m / 3) + 2 := by omega
      have hsum : ∑ j ∈ Finset.range (m + 1), P1550743979367326564.f1 j = 5 * (m / 3) + 2 := by
        rw [show m + 1 = 3 * (m / 3) + 3 by omega]
        exact (hs3 (m / 3)).2.2
      rw [hsum]
      omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have hdiv : n / 3 * 3 ≤ n := Nat.div_mul_le_self n 3
    have hlt : n < (n / 3 + 1) * 3 := by
      have hmod2 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      have hdm := Nat.div_add_mod n 3
      omega
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · have hdiv' : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast hdiv
      linarith
    · have hlt' : (n : ℚ) < (((n / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast hlt
      linarith
  have ha : P1550743979367326564.a n = ∑ j ∈ Finset.range (n + 1), P1550743979367326564.f1 j := by
    simp only [P1550743979367326564.a, SequenceMachineLib.memo_apply]
  have hb : A047217 (n + 1) = (n : ℤ) + 2 * ⌊(n : ℚ) / 3⌋ := by
    simp only [A047217, A047217.P5680528817059073200.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [ha, hb, hfloor]
  exact_mod_cast hs n

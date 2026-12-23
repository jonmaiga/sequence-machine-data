import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, n)%3]-1` -/
theorem A047207.P6309269261632560677.correct : A047207.P6309269261632560677.Spec := by
  intro n
  have hf : ∀ j : ℕ, P6309269261632560677.f1 j = if j % 4 = 2 then 2 else 1 := by
    intro j
    have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by
      have hlt := Nat.mod_lt j (show 0 < 4 by norm_num)
      omega
    have hg : Nat.gcd 4 j = Nat.gcd (j % 4) 4 := Nat.gcd_rec 4 j
    simp only [P6309269261632560677.f1, SequenceMachineLib.memo_apply, hg]
    rcases hmod with h | h | h | h <;> rw [h] <;> decide
  have hper : ∀ j : ℕ, P6309269261632560677.f1 (j + 4) = P6309269261632560677.f1 j := by
    intro j
    rw [hf, hf]
    have hmod : (j + 4) % 4 = j % 4 := by omega
    rw [hmod]
  have ha : ∀ k : ℕ, P6309269261632560677.a k =
      ((∑ j ∈ Finset.range (k + 1), P6309269261632560677.f1 j : ℕ) : ℤ) - 1 := by
    intro k
    simp [P6309269261632560677.a]
  have htarget : ∀ m : ℕ, A047207 (m + 1) =
      P5182596554560112218.a m := by
    intro m
    simp only [A047207, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [htarget n]
  by_cases hn : n < 5
  · have hc : P5182596554560112218.a n =
        ([0, 1, 3, 4, 5] : List ℤ)[n]'(by
          simp only [List.length_cons, List.length_nil]; omega) := by
      simp only [P5182596554560112218.a]
      exact SequenceMachineLib.rec_of_lt _ _ (by
        simp only [List.length_cons, List.length_nil]; omega)
    interval_cases n <;> rw [hc, ha] <;> simp [hf] <;> decide
  · have hn5 : 5 ≤ n := by omega
    have hR : P5182596554560112218.a n =
        P5182596554560112218.a (n - 1) + P5182596554560112218.a (n - 4) -
          P5182596554560112218.a (n - 5) := by
      have hlen : ([0, 1, 3, 4, 5] : List ℤ).length ≤ n := by
        simp only [List.length_cons, List.length_nil]
        omega
      simp only [P5182596554560112218.a]
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      have h1 : n - 1 < n := by omega
      have h2 : n - 4 < n := by omega
      have h3 : n - 5 < n := by omega
      simp [h1, h2, h3]
    have ih1 := ih (n - 1) (by omega)
    have ih4 := ih (n - 4) (by omega)
    have ih5 := ih (n - 5) (by omega)
    rw [htarget (n - 1)] at ih1
    rw [htarget (n - 4)] at ih4
    rw [htarget (n - 5)] at ih5
    rw [hR, ← ih1, ← ih4, ← ih5]
    rw [ha n, ha (n - 1), ha (n - 4), ha (n - 5)]
    have hs1 : (∑ j ∈ Finset.range (n + 1), P6309269261632560677.f1 j) =
        (∑ j ∈ Finset.range ((n - 1) + 1), P6309269261632560677.f1 j) +
          P6309269261632560677.f1 n := by
      have e : (n - 1) + 1 = n := by omega
      rw [e, Finset.sum_range_succ]
    have hs4 : (∑ j ∈ Finset.range ((n - 4) + 1), P6309269261632560677.f1 j) =
        (∑ j ∈ Finset.range ((n - 5) + 1), P6309269261632560677.f1 j) +
          P6309269261632560677.f1 (n - 4) := by
      have e : (n - 4) + 1 = ((n - 5) + 1) + 1 := by omega
      have e2 : (n - 5) + 1 = n - 4 := by omega
      rw [e, Finset.sum_range_succ, e2]
    have hpern : P6309269261632560677.f1 n = P6309269261632560677.f1 (n - 4) := by
      have h := hper (n - 4)
      have e : (n - 4) + 4 = n := by omega
      rwa [e] at h
    have hs1z : ((∑ j ∈ Finset.range (n + 1), P6309269261632560677.f1 j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range ((n - 1) + 1), P6309269261632560677.f1 j : ℕ) : ℤ) +
          (P6309269261632560677.f1 n : ℤ) := by
      exact_mod_cast hs1
    have hs4z : ((∑ j ∈ Finset.range ((n - 4) + 1), P6309269261632560677.f1 j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range ((n - 5) + 1), P6309269261632560677.f1 j : ℕ) : ℤ) +
          (P6309269261632560677.f1 (n - 4) : ℤ) := by
      exact_mod_cast hs4
    have hperz : (P6309269261632560677.f1 n : ℤ) =
        (P6309269261632560677.f1 (n - 4) : ℤ) := by
      exact_mod_cast hpern
    rw [hs1z, hs4z, hperz]
    ring

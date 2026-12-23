import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n*(ratio[or(1, n)]+2)` -/
theorem A047264.P3243747386078533271.correct : A047264.P3243747386078533271.Spec := by
  unfold P3243747386078533271.Spec
  intro n
  have hrec : ∀ m : ℕ, 1 ≤ m →
      A047264.P12676331808566527065.a m =
        (6 * (m + 1) : ℤ) - A047264.P12676331808566527065.a (m - 1) - 7 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := m) (by simp; omega)
    simpa [A047264.P12676331808566527065.a, hlt] using h
  have hb0 : A047264.P12676331808566527065.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := 0) (by simp)
    simpa [A047264.P12676331808566527065.a] using h
  have hpair : ∀ k : ℕ,
      A047264.P12676331808566527065.a (2 * k) = 6 * (k : ℤ) ∧
      A047264.P12676331808566527065.a (2 * k + 1) = 6 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have e : 2 * (0 : ℕ) + 1 = 1 := rfl
        rw [e, hrec 1 (by omega)]
        norm_num [hb0]
    | succ k ih =>
      have h_even : A047264.P12676331808566527065.a (2 * (k + 1)) =
          6 * ((k + 1 : ℕ) : ℤ) := by
        have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        have e2 : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
        rw [e1, hrec (2 * k + 1 + 1) (by omega), e2, ih.2]
        push_cast
        ring
      have h_odd : A047264.P12676331808566527065.a (2 * (k + 1) + 1) =
          6 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have e2 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [hrec (2 * (k + 1) + 1) (by omega), e2, h_even]
        push_cast
        ring
      exact ⟨h_even, h_odd⟩
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ i =>
      have h0 : (1 : ℕ) / 2 = 0 := rfl
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h0, h1, h2]
      simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ i =>
      have h0 : (1 : ℕ) / 2 = 0 := rfl
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, h0, h1, h2]
      simp
  have hf_even : ∀ k : ℕ, P3243747386078533271.f1 (2 * k) = 2 * k + 1 := by
    intro k
    simp only [P3243747386078533271.f1, SequenceMachineLib.memo_apply, hlor_even k]
  have hf_odd : ∀ k : ℕ, P3243747386078533271.f1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    simp only [P3243747386078533271.f1, SequenceMachineLib.memo_apply, hlor_odd k]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
  · subst hk
    have e : k + k = 2 * k := by ring
    rw [e]
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hne : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    simp only [P3243747386078533271.a, SequenceMachineLib.memo_apply, hf_even k, hf_odd k,
      A047264, hsub, (hpair k).1]
    push_cast
    field_simp [hne]
    ring
  · subst hk
    have hf_next : P3243747386078533271.f1 (2 * k + 1 + 1) = 2 * k + 3 := by
      have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e, hf_even (k + 1)]
      ring
    have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    have hne : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    simp only [P3243747386078533271.a, SequenceMachineLib.memo_apply, hf_odd k, hf_next,
      A047264, hsub, (hpair k).2]
    push_cast
    field_simp [hne]
    ring

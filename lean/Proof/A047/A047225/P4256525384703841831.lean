import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-2*or(1, n)-n)` -/
theorem A047225.P4256525384703841831.correct : A047225.P4256525384703841831.Spec := by
  unfold P4256525384703841831.Spec
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have ht1 : Nat.testBit 1 0 = true := by decide
      have hmod0 : (2 * k) % 2 = 0 := by omega
      have hm : Nat.testBit (2 * k) 0 = false := by
        simp [Nat.testBit, Nat.bodd, hmod0]
      have hmod1 : (2 * k + 1) % 2 = 1 := by omega
      have htr : Nat.testBit (2 * k + 1) 0 = true := by
        simp [Nat.testBit, Nat.bodd, hmod1]
      simp [Nat.testBit_lor, ht1, hm, htr]
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2, d3]
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have ht1 : Nat.testBit 1 0 = true := by decide
      have hmod1 : (2 * k + 1) % 2 = 1 := by omega
      have htr : Nat.testBit (2 * k + 1) 0 = true := by
        simp [Nat.testBit, Nat.bodd, hmod1]
      simp [Nat.testBit_lor, ht1, htr]
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_succ, Nat.testBit_lor, hdiv_lor, d1, d2]
  have hb0 : A047225.P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 2) + 6) (n := 0) (by decide)
    simpa [A047225.P18263311134364995427.a] using h
  have hb1 : A047225.P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n (a : ℕ → ℕ) => a (n - 2) + 6) (n := 1) (by decide)
    simpa [A047225.P18263311134364995427.a] using h
  have hb_step : ∀ n : ℕ,
      A047225.P18263311134364995427.a (n + 2) =
        A047225.P18263311134364995427.a n + 6 := by
    intro n
    have hlt : n < n + 2 := by omega
    have hle : ([0, 1] : List ℕ).length ≤ n + 2 := by
      have hlen : ([0, 1] : List ℕ).length = 2 := rfl
      omega
    unfold A047225.P18263311134364995427.a
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp only [Nat.add_sub_cancel, if_pos hlt]
  have hb_pair : ∀ k : ℕ,
      A047225.P18263311134364995427.a (2 * k) = 6 * k ∧
        A047225.P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => constructor <;> simp [hb0, hb1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · have h := hb_step (2 * k)
        have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e1, h, ih1]
        ring
      · have h := hb_step (2 * k + 1)
        have e1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [e1, h, ih2]
        ring
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    have hb := (hb_pair k).1
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp only [P4256525384703841831.a, SequenceMachineLib.memo_apply, A047225,
      Nat.add_sub_cancel]
    rw [hlor_even k, hb]
    push_cast
    rw [abs_of_nonpos]
    ring
    linarith
  · subst hk
    have hb := (hb_pair k).2
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
    simp only [P4256525384703841831.a, SequenceMachineLib.memo_apply, A047225,
      Nat.add_sub_cancel]
    rw [hlor_odd k, hb]
    push_cast
    rw [abs_of_nonpos]
    ring
    linarith

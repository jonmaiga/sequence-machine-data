import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(C(2*n+1, 2*n)/5+n-1)` -/
theorem A047381.P12849620609188004105.correct : A047381.P12849620609188004105.Spec := by
  intro n
  set E : ℕ → ℚ := fun m => (2 * (m : ℚ) + 1) / 5 + ((m : ℚ) - 1) with hEdef
  have hchoose : ∀ m : ℕ, Nat.choose (2 * m + 1) (2 * m) = 2 * m + 1 := by
    intro m
    have h := Nat.choose_symm (show 1 ≤ 2 * m + 1 by omega)
    rw [Nat.choose_one_right] at h
    rw [show 2 * m + 1 - 1 = 2 * m by omega] at h
    exact h
  have hb : ∀ m : ℕ, P12849620609188004105.a m = ⌈E m⌉ := by
    intro m
    simp only [P12849620609188004105.a, SequenceMachineLib.memo_apply, hchoose m, hEdef]
    congr 1
    push_cast
    ring
  have ceil_add_int_aux : ∀ (x : ℚ) (z : ℤ), ⌈x + (z : ℚ)⌉ = ⌈x⌉ + z := by
    intro x z
    have hle : x ≤ (⌈x⌉ : ℚ) := Int.le_ceil x
    have hlt : (⌈x⌉ : ℚ) < x + 1 := Int.ceil_lt_add_one x
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hbrec : ∀ k : ℕ, P12849620609188004105.a (k + 6) =
      P12849620609188004105.a (k + 5) + P12849620609188004105.a (k + 1) -
        P12849620609188004105.a k := by
    intro k
    rw [hb (k + 6), hb (k + 5), hb (k + 1), hb k]
    have h1 : E (k + 1) = E (k + 6) + ((-7 : ℤ) : ℚ) := by
      simp only [hEdef]
      push_cast
      ring
    have h2 : E k = E (k + 5) + ((-7 : ℤ) : ℚ) := by
      simp only [hEdef]
      push_cast
      ring
    rw [h1, h2, ceil_add_int_aux (E (k + 6)) (-7), ceil_add_int_aux (E (k + 5)) (-7)]
    omega
  have hAeq : ∀ m : ℕ, A047381 (m + 1) =
      A047381.P14519443007112795214.a m := by
    intro m
    simp [A047381]
  have hstep : ∀ k : ℕ, A047381.P14519443007112795214.a (k + 6) =
      A047381.P14519443007112795214.a (k + 5) +
        A047381.P14519443007112795214.a (k + 1) -
        A047381.P14519443007112795214.a k := by
    intro k
    have hlen : ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ k + 6 := by
      show 6 ≤ k + 6
      omega
    simp only [A047381.P14519443007112795214.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have e1 : k + 6 - 1 = k + 5 := by omega
    have e2 : k + 6 - 5 = k + 1 := by omega
    have e3 : k + 6 - 6 = k := by omega
    simp [e1, e2, e3, show k + 5 < k + 6 by omega,
      show k + 1 < k + 6 by omega, show k < k + 6 by omega]
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 6
  · rw [hAeq n, hb n]
    interval_cases n <;>
      simp only [A047381.P14519443007112795214.a] <;>
      rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;>
      simp [hEdef] <;>
      norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [hbrec k, hAeq (k + 6), hstep k, ← hAeq (k + 5), ← hAeq (k + 1),
      ← hAeq k, ← IH (k + 5) (by omega), ← IH (k + 1) (by omega),
      ← IH k (by omega)]

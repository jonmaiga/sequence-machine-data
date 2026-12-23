import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(n-(ϕ-2*or(1, n)))` -/
theorem A047225.P3002678991331209266.correct : A047225.P3002678991331209266.Spec := by
  intro n
  have h0 : P18263311134364995427.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 0) (by norm_num)
    unfold P18263311134364995427.a
    simpa using h
  have h1 : P18263311134364995427.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 1) (by norm_num)
    unfold P18263311134364995427.a
    simpa using h
  have hrec : ∀ m : ℕ, 2 ≤ m → P18263311134364995427.a m = P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    have hlen : ([0, 1] : List ℕ).length ≤ m := by simpa using hm
    unfold P18263311134364995427.a
    rw [SequenceMachineLib.rec_of_le [0, 1] (fun n a => a (n - 2) + 6) hlen]
    have hlt : m - 2 < m := by omega
    simp [hlt]
  have heven : ∀ k : ℕ, P18263311134364995427.a (2 * k) = 6 * k := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
      have e2 : 2 * k + 2 - 2 = 2 * k := by omega
      rw [e1, hrec (2 * k + 2) (by omega), e2, ih]
      ring
  have hodd : ∀ k : ℕ, P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      have e2 : (2 * k + 1) + 2 - 2 = 2 * k + 1 := by omega
      rw [e1, hrec ((2 * k + 1) + 2) (by omega), e2, ih]
      ring
  have hlor_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have hd0 : (1 : ℕ) / 2 = 0 := rfl
      have hd1 : (2 * k) / 2 = k := by omega
      have hd2 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, hd0, hd1, hd2]
      simp
  have hlor_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (2 * k + 1)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have hd0 : (1 : ℕ) / 2 = 0 := rfl
      have hd1 : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.testBit_succ, hd0, hd1]
      simp
  have hs2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsnn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs_gt : (2 : ℝ) < Real.sqrt 5 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - Real.sqrt 5 by linarith) (show (0 : ℝ) ≤ 2 + Real.sqrt 5 by linarith)]
  have hs_lt : Real.sqrt 5 < 3 := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt 5 - 3 by linarith) (show (0 : ℝ) ≤ Real.sqrt 5 + 3 by linarith)]
  have hphi1 : (1 : ℝ) < Real.goldenRatio := by
    unfold Real.goldenRatio
    linarith
  have hphi2 : Real.goldenRatio < 2 := by
    unfold Real.goldenRatio
    linarith
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hmod | hmod
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    simp only [P3002678991331209266.a, A047225, SequenceMachineLib.memo_apply, hsub]
    rw [hlor_even k, heven k, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    have hsub : (2 * k + 1) + 1 - 1 = 2 * k + 1 := by omega
    simp only [P3002678991331209266.a, A047225, SequenceMachineLib.memo_apply, hsub]
    rw [hlor_odd k, hodd k, Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith

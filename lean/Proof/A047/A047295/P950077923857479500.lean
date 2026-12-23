import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047412(n+1)-A002266(n)` -/
theorem A047295.P950077923857479500.correct : A047295.P950077923857479500.Spec := by
  have hB5 : ∀ k, A047412.P4762915060399373107.a (k + 5) =
      A047412.P4762915060399373107.a k + 8 := by
    intro k
    have hk : k < k + 5 := by omega
    unfold A047412.P4762915060399373107.a
    rw [SequenceMachineLib.rec_of_le [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := k + 5) (Nat.le_add_left 5 k)]
    simp [hk]
  have hB0 : A047412.P4762915060399373107.a 0 = 0 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := 0) (by decide)
  have hB1 : A047412.P4762915060399373107.a 1 = 1 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := 1) (by decide)
  have hB2 : A047412.P4762915060399373107.a 2 = 2 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := 2) (by decide)
  have hB3 : A047412.P4762915060399373107.a 3 = 4 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := 3) (by decide)
  have hB4 : A047412.P4762915060399373107.a 4 = 6 :=
    SequenceMachineLib.rec_of_lt [0, 1, 2, 4, 6] (fun n a => a (n - 5) + 8)
      (n := 4) (by decide)
  have hB5v : A047412.P4762915060399373107.a 5 = 8 := by
    have h := hB5 0
    simpa [hB0] using h
  have hA : ∀ m, A047412 (m + 1) =
      (A047412.P4762915060399373107.a m : ℤ) := by
    intro m
    unfold A047412
    rw [show m + 1 - 1 = m by omega]
  have hFloor : ∀ m, A002266 m = ((m / 5 : ℕ) : ℤ) := by
    intro m
    unfold A002266 A002266.P12055520221930490546.a
    simp only [SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    have h1 : (m / 5 : ℕ) * 5 ≤ m := Nat.div_mul_le_self m 5
    have h2 : m < (m / 5 + 1) * 5 := by
      have hmod : m % 5 < 5 := Nat.mod_lt m (by norm_num)
      have hdm : 5 * (m / 5) + m % 5 = m := Nat.div_add_mod m 5
      omega
    have h1q : (((m / 5 : ℕ) : ℤ) : ℚ) * 5 ≤ (m : ℚ) := by
      exact_mod_cast h1
    have h2q : (m : ℚ) < ((((m / 5 : ℕ) : ℤ) : ℚ) + 1) * 5 := by
      exact_mod_cast h2
    constructor <;> linarith
  have hFloor5 : ∀ m, A002266 (m + 5) = A002266 m + 1 := by
    intro m
    rw [hFloor (m + 5), hFloor m, show (m + 5) / 5 = m / 5 + 1 by omega]
    push_cast; ring
  have hLstep : ∀ m, P950077923857479500.a (m + 5) =
      P950077923857479500.a m + 7 := by
    intro m
    have hA5 : A047412 (m + 5 + 1) = A047412 (m + 1) + 8 := by
      rw [hA (m + 5), hA m, hB5 m]
      push_cast; ring
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA5, hFloor5 m]
    ring
  have hO0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]; decide
  have hO1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hO0]; decide
  have hO2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hO0, hO1]; decide
  have hO3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hO0, hO1, hO2];
      decide
  have hO4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hO0, hO1, hO2,
      hO3]; decide
  have hO5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hO0, hO1, hO2,
      hO3, hO4]; decide
  have hD0 : A047295.P5352639374162182621.a 0 = 0 := by exact hO0
  have hD1 : A047295.P5352639374162182621.a 1 = 1 := by exact hO1
  have hD2 : A047295.P5352639374162182621.a 2 = 2 := by exact hO2
  have hD3 : A047295.P5352639374162182621.a 3 = 4 := by exact hO3
  have hD4 : A047295.P5352639374162182621.a 4 = 6 := by exact hO4
  have hD5 : A047295.P5352639374162182621.a 5 = 7 := by exact hO5
  have hL0 : P950077923857479500.a 0 = 0 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 0, hB0, hFloor 0]
    norm_num
  have hL1 : P950077923857479500.a 1 = 1 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 1, hB1, hFloor 1]
    norm_num
  have hL2 : P950077923857479500.a 2 = 2 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 2, hB2, hFloor 2]
    norm_num
  have hL3 : P950077923857479500.a 3 = 4 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 3, hB3, hFloor 3]
    norm_num
  have hL4 : P950077923857479500.a 4 = 6 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 4, hB4, hFloor 4]
    norm_num
  have hL5 : P950077923857479500.a 5 = 7 := by
    unfold P950077923857479500.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hA 5, hB5v, hFloor 5]
    norm_num
  have hR : ∀ k, A047295 (k + 1) =
      A047295.P5352639374162182621.a k := by
    intro k
    simp only [A047295]
    rw [show k + 1 - 1 = k by omega]
  have hDlag : ∀ n, 6 ≤ n →
      A047295.P5352639374162182621.a n =
        A047295.P5352639374162182621.a (n - 1) +
        A047295.P5352639374162182621.a (n - 5) -
        A047295.P5352639374162182621.a (n - 6) := by
    intro n hn
    unfold A047295.P5352639374162182621.a
    simp only [SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1]
      [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; omega)
      (by show 7 ≤ n + 1; omega)]
    simp [Finset.sum_range_succ]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 6
    · interval_cases n <;>
        simp only [hR, hL0, hL1, hL2, hL3, hL4, hL5, hD0, hD1, hD2, hD3, hD4,
          hD5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [hR (m + 6), hDlag (m + 6) (by omega),
        show m + 6 - 1 = m + 5 by omega, show m + 6 - 5 = m + 1 by omega,
        show m + 6 - 6 = m by omega, ← hR (m + 5), ← hR (m + 1), ← hR m,
        ← ih (m + 5) (by omega), ← ih (m + 1) (by omega),
        ← ih m (by omega)]
      have s1 : P950077923857479500.a (m + 6) =
          P950077923857479500.a (m + 1) + 7 := by
        have h := hLstep (m + 1)
        rwa [show m + 1 + 5 = m + 6 by omega] at h
      have s2 : P950077923857479500.a (m + 5) =
          P950077923857479500.a m + 7 := hLstep m
      rw [s1, s2]
      ring

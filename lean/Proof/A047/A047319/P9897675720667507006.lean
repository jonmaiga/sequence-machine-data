import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, n%2)]-1` -/
theorem A047319.P9897675720667507006.correct : A047319.P9897675720667507006.Spec := by
  intro n
  have hf : ∀ k : ℕ, P9897675720667507006.f1 (k + 2) = P9897675720667507006.f1 k := by
    intro k
    have hmod : (k + 2) % 2 = k % 2 := by omega
    simp only [P9897675720667507006.f1, SequenceMachineLib.memo_apply]
    rw [hmod]
  have ha_succ : ∀ k : ℕ, P9897675720667507006.a (k + 1) =
      P9897675720667507006.a k + (P9897675720667507006.f1 (k + 1) : ℤ) := by
    intro k
    simp only [P9897675720667507006.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha_rec : ∀ k : ℕ, P9897675720667507006.a (k + 3) =
      P9897675720667507006.a (k + 2) + P9897675720667507006.a (k + 1) -
        P9897675720667507006.a k := by
    intro k
    have h1 : P9897675720667507006.a (k + 3) = P9897675720667507006.a (k + 2) +
        (P9897675720667507006.f1 (k + 3) : ℤ) := ha_succ (k + 2)
    have h2 : P9897675720667507006.a (k + 1) = P9897675720667507006.a k +
        (P9897675720667507006.f1 (k + 1) : ℤ) := ha_succ k
    have hper : P9897675720667507006.f1 (k + 3) = P9897675720667507006.f1 (k + 1) :=
      hf (k + 1)
    have hperZ : (P9897675720667507006.f1 (k + 3) : ℤ) =
        (P9897675720667507006.f1 (k + 1) : ℤ) := by
      exact_mod_cast hper
    linarith
  have ha0 : P9897675720667507006.a 0 = 5 := by
    norm_num [P9897675720667507006.a, P9897675720667507006.f1, Finset.sum_range_succ]
  have ha1 : P9897675720667507006.a 1 = 6 := by
    norm_num [P9897675720667507006.a, P9897675720667507006.f1, Finset.sum_range_succ]
  have ha2 : P9897675720667507006.a 2 = 12 := by
    norm_num [P9897675720667507006.a, P9897675720667507006.f1, Finset.sum_range_succ]
  have hg_num0 : ([5, 1, 1] : List ℤ).getD 0 0 = 5 := rfl
  have hg_num1 : ([5, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hg_num2 : ([5, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hg_den1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hg_den2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have hc0 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 0 = 5 := by
    rw [SequenceMachineLib.ogf_zero, hg_num0]
  have hc1 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 1 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hc0, hg_num1, hg_den1]
  have hc2 : SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] 2 = 12 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hc0, hc1, hg_num2, hg_den1, hg_den2]
  have hc_rec : ∀ k : ℕ, SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (k + 3) =
      SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (k + 2) +
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (k + 1) -
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] k := by
    intro k
    have hle3 : ([5, 1, 1] : List ℤ).length ≤ k + 3 := by
      show (3 : ℕ) ≤ k + 3
      omega
    have hle4 : ([1, -1, -1, 1] : List ℤ).length ≤ k + 3 + 1 := by
      show (4 : ℕ) ≤ k + 3 + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [5, 1, 1] [1, -1, -1, 1] (k + 3) hle3 hle4
    have hlen : ([1, -1, -1, 1] : List ℤ).length - 1 = 3 := rfl
    rw [hlen] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    have e0 : k + 3 - (0 + 1) = k + 2 := by omega
    have e1 : k + 3 - (1 + 1) = k + 1 := by omega
    have e2 : k + 3 - (2 + 1) = k := by omega
    have hd1 : ([1, -1, -1, 1] : List ℤ).getD (0 + 1) 0 = -1 := rfl
    have hd2 : ([1, -1, -1, 1] : List ℤ).getD (1 + 1) 0 = -1 := rfl
    have hd3 : ([1, -1, -1, 1] : List ℤ).getD (2 + 1) 0 = 1 := rfl
    rw [e0, e1, e2, hd1, hd2, hd3]
    ring
  have htriple : ∀ m : ℕ, P9897675720667507006.a m =
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] m ∧
      P9897675720667507006.a (m + 1) =
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (m + 1) ∧
      P9897675720667507006.a (m + 2) =
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (m + 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · exact ha0.trans hc0.symm
      · exact ha1.trans hc1.symm
      · exact ha2.trans hc2.symm
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      show P9897675720667507006.a (m + 3) =
        SequenceMachineLib.ogf [5, 1, 1] [1, -1, -1, 1] (m + 3)
      rw [ha_rec m, hc_rec m, ih.1, ih.2.1, ih.2.2]
  simpa [A047319, A047319.P1316057527686454446.a] using (htriple n).1

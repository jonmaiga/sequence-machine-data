import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-2))]` with `a(0)=0, a(1)=4, a(2)=3` -/
theorem A047345.P13781783351674150377.correct : A047345.P13781783351674150377.Spec := by
  have hf0 : P13781783351674150377.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 4, 3] (fun n f1 => f1 (n - 2)) (n := 0) (by decide)
    simpa [P13781783351674150377.f1] using h
  have hf1 : P13781783351674150377.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 4, 3] (fun n f1 => f1 (n - 2)) (n := 1) (by decide)
    simpa [P13781783351674150377.f1] using h
  have hf2 : P13781783351674150377.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 4, 3] (fun n f1 => f1 (n - 2)) (n := 2) (by decide)
    simpa [P13781783351674150377.f1] using h
  have hfstep : ∀ n, 3 ≤ n → P13781783351674150377.f1 n = P13781783351674150377.f1 (n - 2) := by
    intro n hn
    have hlen : ([0, 4, 3] : List ℕ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 4, 3] (fun n f1 => f1 (n - 2)) (n := n) hlen
    simpa [P13781783351674150377.f1, show n - 2 < n by omega] using h
  have hfstep2 : ∀ m, 1 ≤ m → P13781783351674150377.f1 (m + 2) = P13781783351674150377.f1 m := by
    intro m hm
    have h := hfstep (m + 2) (by omega)
    have e : m + 2 - 2 = m := by omega
    rw [e] at h
    exact h
  have hf_even : ∀ k, P13781783351674150377.f1 (2 * k) = if k = 0 then 0 else 3 := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k IH =>
        by_cases hk : k = 0
        · subst hk
          simpa using hf2
        · have e1 : 2 * (k + 1) = 2 * k + 2 := by ring
          have hge : 1 ≤ 2 * k := by omega
          rw [e1, hfstep2 (2 * k) hge, IH]
          simp [hk]
  have hf_odd : ∀ k, P13781783351674150377.f1 (2 * k + 1) = 4 := by
    intro k
    induction k with
    | zero => simp [hf1]
    | succ k IH =>
        have e1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [e1, hfstep2 (2 * k + 1) (by omega), IH]
  have hS_even : ∀ k, ∑ j ∈ Finset.range (2 * k + 1), P13781783351674150377.f1 j = 7 * k := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k IH =>
        have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        have hfe : P13781783351674150377.f1 (2 * k + 1 + 1) = 3 := by
          have e2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
          rw [e2, hf_even (k + 1)]
          simp
        rw [e, Finset.sum_range_succ, Finset.sum_range_succ, IH, hf_odd k, hfe]
        ring
  have hS_odd : ∀ k, ∑ j ∈ Finset.range (2 * k + 2), P13781783351674150377.f1 j = 7 * k + 4 := by
    intro k
    have e : 2 * k + 2 = (2 * k + 1) + 1 := by ring
    rw [e, Finset.sum_range_succ, hS_even k, hf_odd k]
  intro n
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    simp only [P13781783351674150377.a, A047345, P6949138983340683766.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hS_even k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · subst hk
    simp only [P13781783351674150377.a, A047345, P6949138983340683766.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hS_odd k]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

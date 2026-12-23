import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-4))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047379.P17708227688630815436.correct : A047379.P17708227688630815436.Spec := by
  have hf0 : P17708227688630815436.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := 0) (by decide)
    simpa [P17708227688630815436.f1] using h
  have hf1 : P17708227688630815436.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := 1) (by decide)
    simpa [P17708227688630815436.f1] using h
  have hf2 : P17708227688630815436.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := 2) (by decide)
    simpa [P17708227688630815436.f1] using h
  have hf3 : P17708227688630815436.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := 3) (by decide)
    simpa [P17708227688630815436.f1] using h
  have hf4 : P17708227688630815436.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := 4) (by decide)
    simpa [P17708227688630815436.f1] using h
  have hfstep4 : ∀ n, 1 ≤ n → P17708227688630815436.f1 (n + 4) = P17708227688630815436.f1 n := by
    intro n hn
    have hlen : ([0, 2, 2, 1, 2] : List ℕ).length ≤ n + 4 := by
      show 5 ≤ n + 4
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 2, 1, 2] (fun n f1 => f1 (n - 4)) (n := n + 4) hlen
    simpa [P17708227688630815436.f1, show n + 4 - 4 = n by omega, show n < n + 4 by omega] using h
  have hsum4 : ∀ n, P17708227688630815436.f1 (n + 1) + P17708227688630815436.f1 (n + 2) + P17708227688630815436.f1 (n + 3) + P17708227688630815436.f1 (n + 4) = 7 := by
    intro n
    induction n with
    | zero =>
      norm_num [hf1, hf2, hf3, hf4]
    | succ k IH =>
      have hper : P17708227688630815436.f1 (k + 5) = P17708227688630815436.f1 (k + 1) := by
        have h := hfstep4 (k + 1) (by omega)
        rwa [show k + 1 + 4 = k + 5 by omega] at h
      simp only [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega, show k + 1 + 4 = k + 5 by omega]
      omega
  have ha_def : ∀ n, P17708227688630815436.a n = ∑ j ∈ Finset.range (n + 1), P17708227688630815436.f1 j := by
    intro n
    rfl
  have ha_succ : ∀ n, P17708227688630815436.a (n + 1) = P17708227688630815436.a n + P17708227688630815436.f1 (n + 1) := by
    intro n
    rw [ha_def (n + 1), ha_def n, Finset.sum_range_succ]
  have ha4 : ∀ n, P17708227688630815436.a (n + 4) = P17708227688630815436.a n + 7 := by
    intro n
    have e4 : P17708227688630815436.a (n + 4) = P17708227688630815436.a (n + 3) + P17708227688630815436.f1 (n + 4) := ha_succ (n + 3)
    have e3 : P17708227688630815436.a (n + 3) = P17708227688630815436.a (n + 2) + P17708227688630815436.f1 (n + 3) := ha_succ (n + 2)
    have e2 : P17708227688630815436.a (n + 2) = P17708227688630815436.a (n + 1) + P17708227688630815436.f1 (n + 2) := ha_succ (n + 1)
    have e1 : P17708227688630815436.a (n + 1) = P17708227688630815436.a n + P17708227688630815436.f1 (n + 1) := ha_succ n
    rw [e4, e3, e2, e1]
    have hs := hsum4 n
    omega
  have hBstep : ∀ n, A047379 (n + 4 + 1) = A047379 (n + 1) + 7 := by
    intro n
    simp only [A047379, A047379.P17549480005259058231.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    ring
  intro n
  refine Nat.strong_induction_on n ?_
  intro n IH
  by_cases hn : n < 5
  · interval_cases n <;> norm_num [ha_def, hf0, hf1, hf2, hf3, hf4, Finset.sum_range_succ, A047379, A047379.P17549480005259058231.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hm := IH m (by omega)
    rw [ha4 m]
    push_cast
    rw [hBstep m, hm]

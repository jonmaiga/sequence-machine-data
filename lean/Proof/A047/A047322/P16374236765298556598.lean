import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(2-a(n-4))²]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=1, a(4)=1` -/
theorem A047322.P16374236765298556598.correct : A047322.P16374236765298556598.Spec := by
  have hf0 : P16374236765298556598.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 0) (by decide)
    simpa [P16374236765298556598.f1] using h
  have hf1 : P16374236765298556598.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 1) (by decide)
    simpa [P16374236765298556598.f1] using h
  have hf2 : P16374236765298556598.f1 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 2) (by decide)
    simpa [P16374236765298556598.f1] using h
  have hf3 : P16374236765298556598.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 3) (by decide)
    simpa [P16374236765298556598.f1] using h
  have hf4 : P16374236765298556598.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := 4) (by decide)
    simpa [P16374236765298556598.f1] using h
  have hf_step : ∀ k, 5 ≤ k →
      P16374236765298556598.f1 k = (2 - P16374236765298556598.f1 (k - 4)) ^ 2 := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 1, 1] : List ℤ)
      (fun n f1 => (2 - f1 (n - 4)) ^ 2) (n := k)
      (by have hl : ([0, 1, 4, 1, 1] : List ℤ).length = 5 := rfl; omega)
    have hlt : k - 4 < k := by omega
    simpa [P16374236765298556598.f1, hlt] using h
  have hb0 : A047322.P466462821680906753.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047322.P466462821680906753.a] using h
  have hb1 : A047322.P466462821680906753.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047322.P466462821680906753.a] using h
  have hb2 : A047322.P466462821680906753.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047322.P466462821680906753.a] using h
  have hb3 : A047322.P466462821680906753.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047322.P466462821680906753.a] using h
  have hb4 : A047322.P466462821680906753.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047322.P466462821680906753.a] using h
  have hb_step : ∀ k, 5 ≤ k →
      A047322.P466462821680906753.a k =
        A047322.P466462821680906753.a (k - 1) +
          A047322.P466462821680906753.a (k - 4) -
            A047322.P466462821680906753.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k)
      (by have hl : ([0, 1, 5, 6, 7] : List ℤ).length = 5 := rfl; omega)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047322.P466462821680906753.a, h1, h4, h5] using h
  have hf_val : ∀ k, 1 ≤ k →
      P16374236765298556598.f1 k = 1 ∨ P16374236765298556598.f1 k = 4 := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro hk
    by_cases hk5 : k < 5
    · interval_cases k <;> simp [hf1, hf2, hf3, hf4]
    · have hk5' : 5 ≤ k := by omega
      rw [hf_step k hk5']
      have hih := ih (k - 4) (by omega) (by omega)
      rcases hih with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
  have hf_period : ∀ k, 5 ≤ k →
      P16374236765298556598.f1 k = P16374236765298556598.f1 (k - 4) := by
    intro k hk
    rw [hf_step k hk]
    have hv := hf_val (k - 4) (by omega)
    rcases hv with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hpa_succ : ∀ k, 1 ≤ k →
      P16374236765298556598.a k =
        P16374236765298556598.a (k - 1) + P16374236765298556598.f1 k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, P16374236765298556598.a,
      SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hpa0 : P16374236765298556598.a 0 = 0 := by
    simp [P16374236765298556598.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hpa1 : P16374236765298556598.a 1 = 1 := by
    simp [P16374236765298556598.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hpa2 : P16374236765298556598.a 2 = 5 := by
    simp [P16374236765298556598.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hpa3 : P16374236765298556598.a 3 = 6 := by
    simp [P16374236765298556598.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hpa4 : P16374236765298556598.a 4 = 7 := by
    simp [P16374236765298556598.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4]
  have hmain : ∀ n, P16374236765298556598.a n =
      A047322.P466462821680906753.a n := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hn : n < 5
    · interval_cases n <;>
        simp [hpa0, hpa1, hpa2, hpa3, hpa4, hb0, hb1, hb2, hb3, hb4]
    · have hn5 : 5 ≤ n := by omega
      have hb := hb_step n hn5
      have ih1 := ih (n - 1) (by omega)
      have ih4 := ih (n - 4) (by omega)
      have ih5 := ih (n - 5) (by omega)
      have hsucc_n := hpa_succ n (by omega)
      have hsucc_4 := hpa_succ (n - 4) (by omega)
      have hper := hf_period n hn5
      have e : (n - 4) - 1 = n - 5 := by omega
      rw [e] at hsucc_4
      rw [hsucc_n, hb, ← ih1, ← ih4, ← ih5, hper, hsucc_4]
      ring
  intro n
  have h := hmain n
  simp only [A047322, Nat.add_sub_cancel]
  exact h

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3, a(4)=1` -/
theorem A047269.P12560663634771623904.correct : A047269.P12560663634771623904.Spec := by
  have hf0 : P12560663634771623904.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 1, 1, 3, 1] : List ℕ).length := by
      show (0 : ℕ) < 5
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := 0) hlen
    simpa [P12560663634771623904.f1] using h
  have hf1v : P12560663634771623904.f1 1 = 1 := by
    have hlen : (1 : ℕ) < ([0, 1, 1, 3, 1] : List ℕ).length := by
      show (1 : ℕ) < 5
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := 1) hlen
    simpa [P12560663634771623904.f1] using h
  have hf2v : P12560663634771623904.f1 2 = 1 := by
    have hlen : (2 : ℕ) < ([0, 1, 1, 3, 1] : List ℕ).length := by
      show (2 : ℕ) < 5
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := 2) hlen
    simpa [P12560663634771623904.f1] using h
  have hf3v : P12560663634771623904.f1 3 = 3 := by
    have hlen : (3 : ℕ) < ([0, 1, 1, 3, 1] : List ℕ).length := by
      show (3 : ℕ) < 5
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := 3) hlen
    simpa [P12560663634771623904.f1] using h
  have hf4v : P12560663634771623904.f1 4 = 1 := by
    have hlen : (4 : ℕ) < ([0, 1, 1, 3, 1] : List ℕ).length := by
      show (4 : ℕ) < 5
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := 4) hlen
    simpa [P12560663634771623904.f1] using h
  have hfstep : ∀ j : ℕ, 5 ≤ j →
      P12560663634771623904.f1 j = P12560663634771623904.f1 (j - 4) := by
    intro j hj
    have hlen : ([0, 1, 1, 3, 1] : List ℕ).length ≤ j := by
      show (5 : ℕ) ≤ j
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 1, 3, 1]
      (fun n f1 => f1 (n - 4)) (n := j) hlen
    simpa [P12560663634771623904.f1, show j - 4 < j by omega] using h
  have hfchar : ∀ j : ℕ, 1 ≤ j →
      (P12560663634771623904.f1 j : ℤ) = if j % 4 = 3 then 3 else 1 := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih hj1
    by_cases hlt : j < 5
    · interval_cases j <;> simp [hf0, hf1v, hf2v, hf3v, hf4v]
    · have hge : 5 ≤ j := by omega
      have hstep : P12560663634771623904.f1 j =
          P12560663634771623904.f1 (j - 4) := hfstep j hge
      have hih := ih (j - 4) (by omega) (by omega)
      have hmod : (j - 4) % 4 = j % 4 := by omega
      rw [hstep, hih, hmod]
  have hs : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), (P12560663634771623904.f1 j : ℤ)) =
        (n : ℤ) + 2 * (((n + 1) / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      simp [hf0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), (P12560663634771623904.f1 j : ℤ)) =
        (((k + 1 : ℕ) : ℤ) + 2 * (((k + 1 + 1) / 4 : ℕ) : ℤ))
      rw [Finset.sum_range_succ, ih, hfchar (k + 1) (by omega)]
      by_cases hmod : (k + 1) % 4 = 3
      · have hdiv : (k + 1 + 1) / 4 = (k + 1) / 4 + 1 := by omega
        rw [if_pos hmod, hdiv]
        push_cast
        ring
      · have hdiv : (k + 1 + 1) / 4 = (k + 1) / 4 := by omega
        rw [if_neg hmod, hdiv]
        push_cast
        ring
  have hfloor : ∀ n : ℕ, ⌊((n : ℚ) + 1) / 4⌋ = (((n + 1) / 4 : ℕ) : ℤ) := by
    intro n
    have hcast : ∀ m : ℕ, (((m : ℤ) : ℚ)) = (m : ℚ) := by
      intro m
      simp
    rw [Int.floor_eq_iff]
    have h1nat : 4 * ((n + 1) / 4) ≤ n + 1 := by omega
    have h2nat : n + 1 < 4 * (((n + 1) / 4) + 1) := by omega
    have h1 : (4 : ℚ) * (((n + 1) / 4 : ℕ) : ℚ) ≤ (n : ℚ) + 1 := by
      have hc : ((4 * ((n + 1) / 4) : ℕ) : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast h1nat
      push_cast at hc
      linarith
    have h2 : (n : ℚ) + 1 < (4 : ℚ) * ((((n + 1) / 4 : ℕ) : ℚ) + 1) := by
      have hc : ((n + 1 : ℕ) : ℚ) < ((4 * (((n + 1) / 4) + 1) : ℕ) : ℚ) := by
        exact_mod_cast h2nat
      push_cast at hc
      linarith
    refine ⟨?_, ?_⟩ <;> simp only [hcast] <;> linarith
  intro n
  have ha : P12560663634771623904.a n =
      ∑ j ∈ Finset.range (n + 1), P12560663634771623904.f1 j := by
    simp only [P12560663634771623904.a, SequenceMachineLib.memo_apply]
  have hb : A047269 (n + 1) =
      (n : ℤ) + 2 * (((n + 1) / 4 : ℕ) : ℤ) := by
    simp only [A047269, A047269.P17480727104788875.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor n]
  rw [ha]
  push_cast
  rw [hs n, hb]

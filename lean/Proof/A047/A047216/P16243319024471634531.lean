import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(4^((n-1)%2))]` -/
theorem A047216.P16243319024471634531.correct : A047216.P16243319024471634531.Spec := by
  intro n
  have hf0 : A047216.P16243319024471634531.f1 0 = 1 := by
    have hexp : Int.tmod (((0 : ℕ) : ℤ) - 1) 2 = -1 := by decide
    simp only [A047216.P16243319024471634531.f1, SequenceMachineLib.memo_apply, hexp]
    norm_num
  have hf_odd : ∀ k : ℕ, A047216.P16243319024471634531.f1 (2 * k + 1) = 1 := by
    intro k
    have hexp : Int.tmod (((2 * k + 1 : ℕ) : ℤ) - 1) 2 = 0 := by
      have h1 : (((2 * k + 1 : ℕ) : ℤ) - 1) = ((2 * k : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h1]
      simp [Int.tmod]
    simp only [A047216.P16243319024471634531.f1, SequenceMachineLib.memo_apply, hexp]
    norm_num
  have hf_even : ∀ k : ℕ, A047216.P16243319024471634531.f1 (2 * k + 2) = 4 := by
    intro k
    have hexp : Int.tmod (((2 * k + 2 : ℕ) : ℤ) - 1) 2 = 1 := by
      have h1 : (((2 * k + 2 : ℕ) : ℤ) - 1) = ((2 * k + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h1]
      simp [Int.tmod]
    simp only [A047216.P16243319024471634531.f1, SequenceMachineLib.memo_apply, hexp]
    norm_num
  have hpair : ∀ k : ℕ, A047216.P16243319024471634531.f1 (k + 1) +
      A047216.P16243319024471634531.f1 (k + 2) = 5 := by
    intro k
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have e1 : k + 1 = 2 * r + 1 := by omega
      have e2 : k + 2 = 2 * r + 2 := by omega
      rw [e1, e2, hf_odd r, hf_even r]
      norm_num
    · have e1 : k + 1 = 2 * r + 2 := by omega
      have e2 : k + 2 = 2 * (r + 1) + 1 := by omega
      rw [e1, e2, hf_even r, hf_odd (r + 1)]
      norm_num
  have hSdef : ∀ m : ℕ, A047216.P16243319024471634531.a m =
      ∑ j ∈ Finset.range (m + 1), A047216.P16243319024471634531.f1 j := by
    intro m
    simp only [A047216.P16243319024471634531.a, SequenceMachineLib.memo_apply]
  have hSstep : ∀ m : ℕ, A047216.P16243319024471634531.a (m + 1) =
      A047216.P16243319024471634531.a m +
        A047216.P16243319024471634531.f1 (m + 1) := by
    intro m
    rw [hSdef (m + 1), hSdef m]
    exact Finset.sum_range_succ _ _
  have hS2 : ∀ m : ℕ, A047216.P16243319024471634531.a (m + 2) =
      A047216.P16243319024471634531.a m + 5 := by
    intro m
    have h1 := hSstep (m + 1)
    have h0 := hSstep m
    have hp := hpair m
    have e : m + 1 + 1 = m + 2 := by omega
    rw [e] at h1
    linarith
  have hS0 : A047216.P16243319024471634531.a 0 = 1 := by
    rw [hSdef 0]
    simp [hf0]
  have hT0 : A047216.P8081485729369326129.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7)
      (show (0 : ℕ) < ([1] : List ℤ).length by simp)
    simpa [A047216.P8081485729369326129.a] using h
  have hTsucc : ∀ m : ℕ, A047216.P8081485729369326129.a (m + 1) =
      5 * (m : ℤ) + 3 - A047216.P8081485729369326129.a m := by
    intro m
    have hle : ([1] : List ℤ).length ≤ m + 1 := by simp
    have h := SequenceMachineLib.rec_of_le [1]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) hle
    simp only [A047216.P8081485729369326129.a]
    simp at h
    push_cast at h
    linarith
  have hT2 : ∀ m : ℕ, A047216.P8081485729369326129.a (m + 2) =
      A047216.P8081485729369326129.a m + 5 := by
    intro m
    have h1 := hTsucc (m + 1)
    have h0 := hTsucc m
    have e : m + 1 + 1 = m + 2 := by omega
    rw [e] at h1
    push_cast at h1 h0
    linarith
  have hf1one : A047216.P16243319024471634531.f1 1 = 1 := by
    have h := hf_odd 0
    simpa using h
  have hS1 : A047216.P16243319024471634531.a 1 = 2 := by
    have h := hSstep 0
    have e : (0 : ℕ) + 1 = 1 := by omega
    rw [e, hS0, hf1one] at h
    omega
  have hT1 : A047216.P8081485729369326129.a 1 = 2 := by
    have h := hTsucc 0
    have e : (0 : ℕ) + 1 = 1 := by omega
    rw [e, hT0] at h
    push_cast at h
    linarith
  have key : ∀ m : ℕ, A047216.P16243319024471634531.a m =
        A047216.P8081485729369326129.a m ∧
      A047216.P16243319024471634531.a (m + 1) =
        A047216.P8081485729369326129.a (m + 1) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [hS0, hT0]
      · show A047216.P16243319024471634531.a 1 =
          A047216.P8081485729369326129.a 1
        rw [hS1, hT1]
    | succ m IH =>
      constructor
      · exact IH.2
      · show A047216.P16243319024471634531.a (m + 2) =
          A047216.P8081485729369326129.a (m + 2)
        rw [hS2 m, hT2 m, IH.1]
  have hR : A047216 (n + 1) = A047216.P8081485729369326129.a n := by
    simp [A047216]
  rw [hR]
  exact (key n).1

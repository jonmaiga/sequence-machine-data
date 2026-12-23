import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A109613(n)+2*(n+1)` -/
theorem A047270.P1088748378445298880.correct : A047270.P1088748378445298880.Spec := by
  intro n
  have hb0 : P15727693448876190263.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n := 0) (by decide)
    simpa [P15727693448876190263.a] using h
  have hb1 : P15727693448876190263.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) (n := 1) (by decide)
    simpa [P15727693448876190263.a] using h
  have hb_step : ∀ k, P15727693448876190263.a (k + 2) = P15727693448876190263.a k + 6 := by
    intro k
    have hle : ([3, 5] : List ℕ).length ≤ k + 2 := by
      show 2 ≤ k + 2
      omega
    have h := SequenceMachineLib.rec_of_le ([3, 5] : List ℕ) (fun n a => a (n - 2) + 6) hle
    have hk : k < k + 2 := by omega
    simpa [P15727693448876190263.a, hk] using h
  have hA0 : A109613 0 = 1 := by
    have hf : ⌊(((0 : ℕ) : ℚ) / 2)⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> norm_num
    simp only [A109613, A109613.P11033607296544520888.a, SequenceMachineLib.memo_apply]
    rw [hf]
    norm_num
  have hA1 : A109613 1 = 1 := by
    have hf : ⌊(((1 : ℕ) : ℚ) / 2)⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> norm_num
    simp only [A109613, A109613.P11033607296544520888.a, SequenceMachineLib.memo_apply]
    rw [hf]
    norm_num
  have hA_step : ∀ k, A109613 (k + 2) = A109613 k + 2 := by
    intro k
    simp only [A109613, A109613.P11033607296544520888.a, SequenceMachineLib.memo_apply]
    have hdiv : (((k + 2 : ℕ) : ℚ) / 2) = (k : ℚ) / 2 + 1 := by
      push_cast
      ring
    rw [hdiv, Int.floor_add_one]
    ring
  have hpair : ∀ m, A109613 m + (2 * (m + 1) : ℤ) = (P15727693448876190263.a m : ℤ) ∧
      A109613 (m + 1) + (2 * ((m + 1) + 1) : ℤ) = (P15727693448876190263.a (m + 1) : ℤ) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [hA0, hb0]
        norm_num
      · simp only [zero_add]
        rw [hA1, hb1]
        norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hidx : m + 1 + 1 = m + 2 := by omega
      rw [hidx, hA_step m, hb_step m]
      push_cast
      have h1 := ih.1
      linarith
  have hn := (hpair n).1
  simp only [P1088748378445298880.a, SequenceMachineLib.memo_apply, A047270, Nat.add_sub_cancel]
  exact hn

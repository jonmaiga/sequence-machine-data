import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((5*(n+1)-3)/2)` -/
theorem A047219.P12740049428534721609.correct : A047219.P12740049428534721609.Spec := by
  intro n
  have h0 : P1237294872039489274.a 0 = 1 := by
    show SequenceMachineLib.rec ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([1, 3] : List ℕ).length by norm_num)] <;> simp
  have h1 : P1237294872039489274.a 1 = 3 := by
    show SequenceMachineLib.rec ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) 1 = 3
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([1, 3] : List ℕ).length by norm_num)] <;> simp
  have hrec : ∀ m, 2 ≤ m → P1237294872039489274.a m = P1237294872039489274.a (m - 2) + 5 := by
    intro m hm
    have hm' : ([1, 3] : List ℕ).length ≤ m := by simpa using hm
    show SequenceMachineLib.rec ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) m =
      SequenceMachineLib.rec ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (m - 2) + 5
    rw [SequenceMachineLib.rec_of_le _ _ hm']
    simp [show m - 2 < m by omega]
  have hshift : ∀ x : ℚ, ⌊x + 5⌋ = ⌊x⌋ + 5 := by
    intro x
    rw [Int.floor_eq_iff]
    have hle := Int.floor_le x
    have hlt := Int.lt_floor_add_one x
    push_cast
    constructor <;> linarith
  have key : ∀ k, (P1237294872039489274.a k : ℤ) =
      ⌊((5 * (k + 1) : ℤ) - 3 : ℚ) / 2⌋ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 2
      · interval_cases k
        · rw [h0]
          symm
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨?_, ?_⟩ <;> norm_num
        · rw [h1]
          symm
          rw [Int.floor_eq_iff]
          push_cast
          refine ⟨?_, ?_⟩ <;> norm_num
      · push_neg at hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hrecm : P1237294872039489274.a (m + 2) = P1237294872039489274.a m + 5 := by
          simpa using hrec (m + 2) (by omega)
        rw [hrecm]
        push_cast
        rw [IH m (by omega)]
        rw [← hshift]
        congr 1
        push_cast
        ring
  simpa [P12740049428534721609.a, A047219] using (key n).symm

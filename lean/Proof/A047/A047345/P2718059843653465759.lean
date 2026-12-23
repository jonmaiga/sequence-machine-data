import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[7-a(n-1)]` with `a(0)=0, a(1)=4` -/
theorem A047345.P2718059843653465759.correct : A047345.P2718059843653465759.Spec := by
  intro n
  have hf0 : P2718059843653465759.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P2718059843653465759.f1] using h
  have hf1 : P2718059843653465759.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P2718059843653465759.f1] using h
  have hf_rec : ∀ k, P2718059843653465759.f1 (k + 2) =
      7 - P2718059843653465759.f1 (k + 1) := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0, 4] : List ℤ)
      (fun n f1 => 7 - f1 (n - 1)) (n := k + 2) (Nat.le_add_left 2 k)
    simpa [P2718059843653465759.f1] using h
  have hpair : ∀ k, P2718059843653465759.f1 (2 * k + 1) = 4 ∧
      P2718059843653465759.f1 (2 * k + 2) = 3 := by
    intro k
    induction k with
    | zero =>
      have hodd : P2718059843653465759.f1 (2 * 0 + 1) = 4 := by
        simpa using hf1
      have heven : P2718059843653465759.f1 (2 * 0 + 2) = 3 := by
        have h := hf_rec 0
        simpa [hf1] using h
      exact ⟨hodd, heven⟩
    | succ k ih =>
      have hodd : P2718059843653465759.f1 (2 * (k + 1) + 1) = 4 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hf_rec (2 * k + 1),
          show 2 * k + 1 + 1 = 2 * k + 2 by ring, ih.2]; norm_num
      have heven : P2718059843653465759.f1 (2 * (k + 1) + 2) = 3 := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 1 + 1) + 2 by ring,
          hf_rec (2 * k + 1 + 1),
          show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring, hodd]; norm_num
      exact ⟨hodd, heven⟩
  have hsum_even : ∀ k, ∑ j ∈ Finset.range (2 * k + 1),
      P2718059843653465759.f1 j = 7 * (k : ℤ) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hpair k).1, (hpair k).2]
      push_cast
      ring
  have hsum_odd : ∀ k, ∑ j ∈ Finset.range (2 * k + 2),
      P2718059843653465759.f1 j = 7 * (k : ℤ) + 4 := by
    intro k
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Finset.sum_range_succ,
      hsum_even k, (hpair k).1]
  have hceil_even : ∀ k : ℕ, ⌈(7 * ((2 * k : ℕ) : ℚ)) / 2⌉ = 7 * (k : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hceil_odd : ∀ k : ℕ, ⌈(7 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌉ =
      7 * (k : ℤ) + 4 := by
    intro k
    rw [Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : n = 2 * k := by rw [hk]; ring
    subst hk2
    simp only [P2718059843653465759.a, A047345,
      A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, hsum_even k, hceil_even k]
  · subst hk
    simp only [P2718059843653465759.a, A047345,
      A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by ring, hsum_odd k, hceil_odd k]

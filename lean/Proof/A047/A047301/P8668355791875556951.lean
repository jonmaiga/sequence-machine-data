import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)!]` with `a(0)=0, a(1)=2, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047301.P8668355791875556951.correct : A047301.P8668355791875556951.Spec := by
  have h0 : P8668355791875556951.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 0) (by simp)
    simp at h
    exact h
  have h1 : P8668355791875556951.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 1) (by simp)
    simp at h
    exact h
  have h2 : P8668355791875556951.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 2) (by simp)
    simp at h
    exact h
  have h3 : P8668355791875556951.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 3) (by simp)
    simp at h
    exact h
  have h4 : P8668355791875556951.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := 4) (by simp)
    simp at h
    exact h
  have hstep5 : ∀ j, P8668355791875556951.f1 (j + 5) = Nat.factorial (P8668355791875556951.f1 j) := by
    intro j
    have h := SequenceMachineLib.rec_of_le ([0, 2, 1, 1, 2] : List ℕ) (fun n f1 => Nat.factorial (f1 (n - 5))) (n := j + 5) (by simp)
    have hj : j < j + 5 := by omega
    simp [hj] at h
    exact h
  have hf1 : ∀ k, P8668355791875556951.f1 (5 * k + 1) = 2 := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
        rw [show 5 * (k + 1) + 1 = (5 * k + 1) + 5 by ring, hstep5, ih]
        decide
  have hf2 : ∀ k, P8668355791875556951.f1 (5 * k + 2) = 1 := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
        rw [show 5 * (k + 1) + 2 = (5 * k + 2) + 5 by ring, hstep5, ih]
        decide
  have hf3 : ∀ k, P8668355791875556951.f1 (5 * k + 3) = 1 := by
    intro k
    induction k with
    | zero => simpa using h3
    | succ k ih =>
        rw [show 5 * (k + 1) + 3 = (5 * k + 3) + 5 by ring, hstep5, ih]
        decide
  have hf4 : ∀ k, P8668355791875556951.f1 (5 * k + 4) = 2 := by
    intro k
    induction k with
    | zero => simpa using h4
    | succ k ih =>
        rw [show 5 * (k + 1) + 4 = (5 * k + 4) + 5 by ring, hstep5, ih]
        decide
  have hf5 : ∀ k, P8668355791875556951.f1 (5 * k + 5) = 1 := by
    intro k
    induction k with
    | zero => simpa [h0] using hstep5 0
    | succ k ih =>
        rw [show 5 * (k + 1) + 5 = (5 * k + 5) + 5 by ring, hstep5, ih]
        decide
  have ha_succ : ∀ m, P8668355791875556951.a (m + 1) = P8668355791875556951.a m + P8668355791875556951.f1 (m + 1) := by
    intro m
    simp only [P8668355791875556951.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ _ (m + 1)]
  have ha0 : P8668355791875556951.a 0 = 0 := by simp [P8668355791875556951.a, h0]
  have ha1 : P8668355791875556951.a 1 = 2 := by simpa [ha0, h1] using ha_succ 0
  have ha2 : P8668355791875556951.a 2 = 3 := by simpa [ha1, h2] using ha_succ 1
  have ha3 : P8668355791875556951.a 3 = 4 := by simpa [ha2, h3] using ha_succ 2
  have ha4 : P8668355791875556951.a 4 = 6 := by simpa [ha3, h4] using ha_succ 3
  have key : ∀ k, P8668355791875556951.a (5 * k) = 7 * k ∧ P8668355791875556951.a (5 * k + 1) = 7 * k + 2 ∧ P8668355791875556951.a (5 * k + 2) = 7 * k + 3 ∧ P8668355791875556951.a (5 * k + 3) = 7 * k + 4 ∧ P8668355791875556951.a (5 * k + 4) = 7 * k + 6 := by
    intro k
    induction k with
    | zero =>
        exact ⟨by simpa using ha0, by simpa using ha1, by simpa using ha2, by simpa using ha3, by simpa using ha4⟩
    | succ k ih =>
        obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih
        have hs0 : P8668355791875556951.a (5 * (k + 1)) = 7 * (k + 1) := by
          rw [show 5 * (k + 1) = (5 * k + 4) + 1 by ring, ha_succ (5 * k + 4), ih4, show (5 * k + 4) + 1 = 5 * k + 5 by ring, hf5 k]
          ring
        have hs1 : P8668355791875556951.a (5 * (k + 1) + 1) = 7 * (k + 1) + 2 := by
          rw [ha_succ (5 * (k + 1)), hs0, hf1 (k + 1)]
        have hs2 : P8668355791875556951.a (5 * (k + 1) + 2) = 7 * (k + 1) + 3 := by
          rw [show 5 * (k + 1) + 2 = (5 * (k + 1) + 1) + 1 by ring, ha_succ (5 * (k + 1) + 1), hs1, show (5 * (k + 1) + 1) + 1 = 5 * (k + 1) + 2 by ring, hf2 (k + 1)]
        have hs3 : P8668355791875556951.a (5 * (k + 1) + 3) = 7 * (k + 1) + 4 := by
          rw [show 5 * (k + 1) + 3 = (5 * (k + 1) + 2) + 1 by ring, ha_succ (5 * (k + 1) + 2), hs2, show (5 * (k + 1) + 2) + 1 = 5 * (k + 1) + 3 by ring, hf3 (k + 1)]
        have hs4 : P8668355791875556951.a (5 * (k + 1) + 4) = 7 * (k + 1) + 6 := by
          rw [show 5 * (k + 1) + 4 = (5 * (k + 1) + 3) + 1 by ring, ha_succ (5 * (k + 1) + 3), hs3, show (5 * (k + 1) + 3) + 1 = 5 * (k + 1) + 4 by ring, hf4 (k + 1)]
        exact ⟨hs0, hs1, hs2, hs3, hs4⟩
  intro n
  obtain ⟨k, r, hr, hn⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r := ⟨n / 5, n % 5, Nat.mod_lt n (by norm_num), by omega⟩
  subst hn
  interval_cases r
  · have ha := (key k).1
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have ha := (key k).2.1
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have ha := (key k).2.2.1
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have ha := (key k).2.2.2.1
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · have ha := (key k).2.2.2.2
    simp only [A047301, A047301.P17165125313469114457.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, add_zero]
    rw [ha]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith

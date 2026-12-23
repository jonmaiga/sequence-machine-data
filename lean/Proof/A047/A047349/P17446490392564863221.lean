import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047349.P17446490392564863221.correct : A047349.P17446490392564863221.Spec := by
  intro n
  have hf0 : P17446490392564863221.f1 0 = 0 := by
    have hlen : (0 : ℕ) < ([0, 2, 2, 3] : List ℕ).length := by
      show (0 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 0) hlen
    simpa [P17446490392564863221.f1] using h
  have hf : ∀ k : ℕ, 1 ≤ k →
      P17446490392564863221.f1 k = if k % 3 = 0 then 3 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1
      by_cases hk4 : k < 4
      · have h1v : P17446490392564863221.f1 1 = 2 := by
          have hlen : (1 : ℕ) < ([0, 2, 2, 3] : List ℕ).length := by
            show (1 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3]
            (fun n f1 => f1 (n - 3)) (n := 1) hlen
          simpa [P17446490392564863221.f1] using h
        have h2v : P17446490392564863221.f1 2 = 2 := by
          have hlen : (2 : ℕ) < ([0, 2, 2, 3] : List ℕ).length := by
            show (2 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3]
            (fun n f1 => f1 (n - 3)) (n := 2) hlen
          simpa [P17446490392564863221.f1] using h
        have h3v : P17446490392564863221.f1 3 = 3 := by
          have hlen : (3 : ℕ) < ([0, 2, 2, 3] : List ℕ).length := by
            show (3 : ℕ) < 4
            omega
          have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 3]
            (fun n f1 => f1 (n - 3)) (n := 3) hlen
          simpa [P17446490392564863221.f1] using h
        have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [h1v]
          norm_num
        · rw [h2v]
          norm_num
        · rw [h3v]
          norm_num
      · have hlen : ([0, 2, 2, 3] : List ℕ).length ≤ k := by
          show (4 : ℕ) ≤ k
          omega
        have hfk : P17446490392564863221.f1 k =
            P17446490392564863221.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 2, 3]
            (fun n f1 => f1 (n - 3)) (n := k) hlen
          have hlt : k - 3 < k := by omega
          simpa [P17446490392564863221.f1, hlt] using h
        rw [hfk, ih (k - 3) (by omega) (by omega)]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hmod]
  have hs : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), P17446490392564863221.f1 j =
        n / 3 + 2 * n := by
    intro n
    induction n with
    | zero =>
      simp [hf0]
    | succ n ih =>
      have hf1 := hf (n + 1) (by omega)
      rw [Finset.sum_range_succ, ih, hf1]
      by_cases hmod : (n + 1) % 3 = 0
      · rw [if_pos hmod]
        omega
      · rw [if_neg hmod]
        omega
  have ha : (P17446490392564863221.a n : ℤ) =
      ((∑ j ∈ Finset.range (n + 1), P17446490392564863221.f1 j : ℕ) : ℤ) := by
    simp only [P17446490392564863221.a, SequenceMachineLib.memo_apply]
  have hb : A047349 (n + 1) =
      ⌊(n : ℚ) / 3⌋ + (2 * (n : ℤ)) := by
    simp only [A047349,
      A047349.P15323562708383283295.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : n / 3 * 3 ≤ n := by omega
      have h1q : ((n / 3 : ℕ) : ℚ) * 3 ≤ (n : ℚ) := by
        exact_mod_cast h1
      simp only [Int.cast_natCast]
      linarith
    · have h2 : n < (n / 3 + 1) * 3 := by omega
      have h2q : (n : ℚ) < ((n / 3 : ℕ) : ℚ) * 3 + 3 := by
        have h2' : (n : ℚ) < (((n / 3 + 1 : ℕ)) : ℚ) * 3 := by
          exact_mod_cast h2
        push_cast at h2'
        linarith
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
  rw [ha, hs n, hb, hfloor]; push_cast; ring

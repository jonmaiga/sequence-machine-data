import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `1+ceil(7*n/3)` -/
theorem A047290.P4397303061666125306.correct : A047290.P4397303061666125306.Spec := by
  have hceil0 : ∀ k : ℕ, ⌈(7 * ((3 * k : ℕ) : ℚ)) / 3⌉ = 7 * (k : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil1 : ∀ k : ℕ, ⌈(7 * ((3 * k + 1 : ℕ) : ℚ)) / 3⌉ = 7 * (k : ℤ) + 3 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil2 : ∀ k : ℕ, ⌈(7 * ((3 * k + 2 : ℕ) : ℚ)) / 3⌉ = 7 * (k : ℤ) + 5 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have key : ∀ m : ℕ, A047290.P11639142767701479755.a m = 1 + ⌈(7 * (m : ℚ)) / 3⌉ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · norm_num [A047290.P11639142767701479755.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047290.P11639142767701479755.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047290.P11639142767701479755.a, SequenceMachineLib.rec_of_lt]
        · norm_num [A047290.P11639142767701479755.a, SequenceMachineLib.rec_of_lt]
      · push_neg at hm
        have h1 : m - 1 < m := by omega
        have h2 : m - 3 < m := by omega
        have h3 : m - 4 < m := by omega
        have hstep : A047290.P11639142767701479755.a m =
            A047290.P11639142767701479755.a (m - 1) +
            A047290.P11639142767701479755.a (m - 3) -
            A047290.P11639142767701479755.a (m - 4) := by
          unfold A047290.P11639142767701479755.a
          rw [SequenceMachineLib.rec_of_le [(1 : ℤ), 4, 6, 8]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp; omega)]
          simp [h1, h2, h3]
        rw [hstep, ih (m - 1) h1, ih (m - 3) h2, ih (m - 4) h3]
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hmod with hmod | hmod | hmod
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 3 * t + 6 := ⟨m / 3 - 2, by omega⟩
          have e1 : m - 1 = 3 * (t + 1) + 2 := by omega
          have e3 : m - 3 = 3 * (t + 1) := by omega
          have e4 : m - 4 = 3 * t + 2 := by omega
          have e0 : m = 3 * (t + 2) := by omega
          rw [e1, e3, e4, e0, hceil2 (t + 1), hceil0 (t + 1), hceil2 t, hceil0 (t + 2)]
          push_cast
          ring
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 3 * t + 4 := ⟨m / 3 - 1, by omega⟩
          have e1 : m - 1 = 3 * (t + 1) := by omega
          have e3 : m - 3 = 3 * t + 1 := by omega
          have e4 : m - 4 = 3 * t := by omega
          have e0 : m = 3 * (t + 1) + 1 := by omega
          rw [e1, e3, e4, e0, hceil0 (t + 1), hceil1 t, hceil0 t, hceil1 (t + 1)]
          push_cast
          ring
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 3 * t + 5 := ⟨m / 3 - 1, by omega⟩
          have e1 : m - 1 = 3 * (t + 1) + 1 := by omega
          have e3 : m - 3 = 3 * t + 2 := by omega
          have e4 : m - 4 = 3 * t + 1 := by omega
          have e0 : m = 3 * (t + 1) + 2 := by omega
          rw [e1, e3, e4, e0, hceil1 (t + 1), hceil2 t, hceil1 t, hceil2 (t + 1)]
          push_cast
          ring
  intro n
  have hL : P4397303061666125306.a n = 1 + ⌈(7 * (n : ℚ)) / 3⌉ := rfl
  have hR : A047290 (n + 1) = A047290.P11639142767701479755.a n := by
    simp [A047290]
  rw [hL, hR]
  exact (key n).symm

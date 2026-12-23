import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[floor((1/3-n)²)]` -/
theorem A047267.P5646621325649247061.correct : A047267.P5646621325649247061.Spec := by
  show ∀ n, P5646621325649247061.a n = A047267 (n + 1)
  have hf0 : ∀ k : ℕ, P5646621325649247061.f1 (3 * k) =
      9 * (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
    intro k
    simp only [P5646621325649247061.f1, SequenceMachineLib.memo_apply]
    have e : ((1 : ℚ) / 3 - ((3 * k : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 - 2 * (k : ℤ)) : ℤ) : ℚ) + 1 / 9 := by
      push_cast
      ring
    rw [e, Int.floor_eq_iff]
    constructor <;> linarith
  have hf1 : ∀ k : ℕ, P5646621325649247061.f1 (3 * k + 1) =
      9 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
    intro k
    simp only [P5646621325649247061.f1, SequenceMachineLib.memo_apply]
    have e : ((1 : ℚ) / 3 - ((3 * k + 1 : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 + 4 * (k : ℤ)) : ℤ) : ℚ) + 4 / 9 := by
      push_cast
      ring
    rw [e, Int.floor_eq_iff]
    constructor <;> linarith
  have hf2 : ∀ k : ℕ, P5646621325649247061.f1 (3 * k + 2) =
      9 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 2 := by
    intro k
    simp only [P5646621325649247061.f1, SequenceMachineLib.memo_apply]
    have e : ((1 : ℚ) / 3 - ((3 * k + 2 : ℕ) : ℚ)) ^ 2 =
        (((9 * (k : ℤ) ^ 2 + 10 * (k : ℤ) + 2) : ℤ) : ℚ) + 7 / 9 := by
      push_cast
      ring
    rw [e, Int.floor_eq_iff]
    constructor <;> linarith
  have ha_form : ∀ n : ℕ, P5646621325649247061.a n =
      2 * (n : ℤ) + (if n % 3 = 2 then 1 else 0) := by
    intro n
    have hcase : ∃ k : ℕ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
      ⟨n / 3, by omega⟩
    rcases hcase with ⟨k, rfl | rfl | rfl⟩
    · simp only [P5646621325649247061.a, SequenceMachineLib.memo_apply]
      rw [hf1 k, hf0 k]
      have hm : (3 * k) % 3 ≠ 2 := by omega
      rw [if_neg hm]
      push_cast
      ring
    · simp only [P5646621325649247061.a, SequenceMachineLib.memo_apply]
      rw [hf2 k, hf1 k]
      have hm : (3 * k + 1) % 3 ≠ 2 := by omega
      rw [if_neg hm]
      push_cast
      ring
    · simp only [P5646621325649247061.a, SequenceMachineLib.memo_apply]
      have eidx : 3 * k + 2 + 1 = 3 * (k + 1) := by ring
      rw [eidx, hf0 (k + 1), hf2 k]
      have hm : (3 * k + 2) % 3 = 2 := by omega
      rw [if_pos hm]
      push_cast
      ring
  have hB : ∀ n : ℕ, P9445888636316524669.a n =
      2 * (n : ℤ) + (if n % 3 = 2 then 1 else 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · have hb : P9445888636316524669.a n =
            ([0, 2, 5, 6] : List ℤ)[n]'(by simpa using hn) :=
          SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)
        interval_cases n <;> simp [hb]
      · have hn4 : 4 ≤ n := by omega
        have hrec : P9445888636316524669.a n =
            P9445888636316524669.a (n - 1) + P9445888636316524669.a (n - 3) -
              P9445888636316524669.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn4)
          have h1 : n - 1 < n := by omega
          have h2 : n - 3 < n := by omega
          have h3 : n - 4 < n := by omega
          simp [h1, h2, h3] at h
          exact h
        rw [hrec, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [c1, c3, c4]
        have m1 : (n - 1) % 3 = (n - 4) % 3 := by omega
        have m3 : (n - 3) % 3 = n % 3 := by omega
        rw [m1, m3]
        split_ifs <;> ring
  intro n
  have e : A047267 (n + 1) = P9445888636316524669.a n := by
    simp [A047267]
  rw [e, ha_form n, hB n]

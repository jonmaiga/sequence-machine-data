import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047261(n+1)+A008620(n)` -/
theorem A047327.P8623199598643686301.correct : A047327.P8623199598643686301.Spec := by
  have hf : ∀ k r : ℕ, r < 3 → ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k r hr
    rw [Int.floor_eq_iff]
    have hrq : (r : ℚ) < 3 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    push_cast
    constructor <;> linarith
  have hDall : ∀ m : ℕ, 4 ≤ m → A008620 m = A008620 (m - 1) + A008620 (m - 3) - A008620 (m - 4) := by
    intro m hm
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ m = 3 * k + r := ⟨m / 3, m % 3, by omega, by omega⟩
    simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
    interval_cases r
    · rw [hf k 0 (by norm_num), show 3 * k + 0 - 1 = 3 * (k - 1) + 2 by omega, hf (k - 1) 2 (by norm_num), show 3 * k + 0 - 3 = 3 * (k - 1) + 0 by omega, hf (k - 1) 0 (by norm_num), show 3 * k + 0 - 4 = 3 * (k - 2) + 2 by omega, hf (k - 2) 2 (by norm_num)]
      omega
    · rw [hf k 1 (by norm_num), show 3 * k + 1 - 1 = 3 * k + 0 by omega, hf k 0 (by norm_num), show 3 * k + 1 - 3 = 3 * (k - 1) + 1 by omega, hf (k - 1) 1 (by norm_num), show 3 * k + 1 - 4 = 3 * (k - 1) + 0 by omega, hf (k - 1) 0 (by norm_num)]
      omega
    · rw [hf k 2 (by norm_num), show 3 * k + 2 - 1 = 3 * k + 1 by omega, hf k 1 (by norm_num), show 3 * k + 2 - 3 = 3 * (k - 1) + 2 by omega, hf (k - 1) 2 (by norm_num), show 3 * k + 2 - 4 = 3 * (k - 1) + 1 by omega, hf (k - 1) 1 (by norm_num)]
      omega
  have hB0 : A047327.P5576792846900131779.a 0 = 3 := by
    simp only [A047327.P5576792846900131779.a]
    rw [SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)] <;> decide
  have hB1 : A047327.P5576792846900131779.a 1 = 5 := by
    simp only [A047327.P5576792846900131779.a]
    rw [SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)] <;> decide
  have hB2 : A047327.P5576792846900131779.a 2 = 6 := by
    simp only [A047327.P5576792846900131779.a]
    rw [SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)] <;> decide
  have hB3 : A047327.P5576792846900131779.a 3 = 10 := by
    simp only [A047327.P5576792846900131779.a]
    rw [SequenceMachineLib.rec_of_lt [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)] <;> decide
  have hC0 : A047261.P2974273248751901373.a 0 = 2 := by
    simp only [A047261.P2974273248751901373.a]
    rw [SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)] <;> decide
  have hC1 : A047261.P2974273248751901373.a 1 = 4 := by
    simp only [A047261.P2974273248751901373.a]
    rw [SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)] <;> decide
  have hC2 : A047261.P2974273248751901373.a 2 = 5 := by
    simp only [A047261.P2974273248751901373.a]
    rw [SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)] <;> decide
  have hC3 : A047261.P2974273248751901373.a 3 = 8 := by
    simp only [A047261.P2974273248751901373.a]
    rw [SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)] <;> decide
  have key : ∀ n, A047327.P5576792846900131779.a n = A047261.P2974273248751901373.a n + A008620 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hB0, hC0]
          simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
          norm_num
        · rw [hB1, hC1]
          simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
          norm_num
        · rw [hB2, hC2]
          simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
          norm_num
        · rw [hB3, hC3]
          simp only [A008620, A008620.P16090772857505074278.a, SequenceMachineLib.memo_apply]
          norm_num
      · push_neg at hn
        have hB : A047327.P5576792846900131779.a n = A047327.P5576792846900131779.a (n - 1) + A047327.P5576792846900131779.a (n - 3) - A047327.P5576792846900131779.a (n - 4) := by
          simp only [A047327.P5576792846900131779.a]
          rw [SequenceMachineLib.rec_of_le [(3 : ℤ), 5, 6, 10] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)]
          simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        have hC : A047261.P2974273248751901373.a n = A047261.P2974273248751901373.a (n - 1) + A047261.P2974273248751901373.a (n - 3) - A047261.P2974273248751901373.a (n - 4) := by
          simp only [A047261.P2974273248751901373.a]
          rw [SequenceMachineLib.rec_of_le [(2 : ℤ), 4, 5, 8] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)]
          simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
        have hD := hDall n hn
        have e1 := IH (n - 1) (by omega)
        have e3 := IH (n - 3) (by omega)
        have e4 := IH (n - 4) (by omega)
        rw [hB, hC, hD, e1, e3, e4]
        ring
  intro n
  simp only [A047327.P8623199598643686301.a, A047261, A047327, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (key n).symm

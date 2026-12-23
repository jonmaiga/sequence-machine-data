import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `-xor(round(5*n/3), -1)` -/
theorem A047206.P3391332381686817400.correct : A047206.P3391332381686817400.Spec := by
  intro n
  have hx : ∀ k : ℤ, Int.xor k (-1) = -k - 1 := by
    intro k
    cases k with
    | ofNat m =>
        rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
        simp [Int.xor, Int.negSucc_eq] <;> omega
    | negSucc m =>
        rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
        simp [Int.xor, Int.negSucc_eq] <;> omega
  have HF0 : ∀ a : ℕ, ⌊5 * (((3 * a : ℕ) : ℚ) / 3) + 1 / 2⌋ = 5 * (a : ℤ) := by
    intro a
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have HF1 : ∀ a : ℕ, ⌊5 * (((3 * a + 1 : ℕ) : ℚ) / 3) + 1 / 2⌋ = 5 * (a : ℤ) + 2 := by
    intro a
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have HF2 : ∀ a : ℕ, ⌊5 * (((3 * a + 2 : ℕ) : ℚ) / 3) + 1 / 2⌋ = 5 * (a : ℤ) + 3 := by
    intro a
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have key : ∀ m : ℕ, SequenceMachineLib.rec [1, 3, 4, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m =
      ⌊5 * ((m : ℚ) / 3) + 1 / 2⌋ + 1 := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m IH
    by_cases hm : m < 4
    · interval_cases m <;> rw [SequenceMachineLib.rec_of_lt _ _ (by decide)] <;> norm_num
    · have hm4 : 4 ≤ m := by omega
      rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm4)]
      dsimp only
      rw [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega),
        if_pos (show m - 4 < m by omega)]
      rw [IH (m - 1) (by omega), IH (m - 3) (by omega), IH (m - 4) (by omega)]
      have hex : ∃ a : ℕ, m = 3 * a ∨ m = 3 * a + 1 ∨ m = 3 * a + 2 := by
        refine ⟨m / 3, ?_⟩
        have h2 : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
        have h1 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      obtain ⟨a, ha⟩ := hex
      rcases ha with rfl | rfl | rfl
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 2 := ⟨a - 2, by omega⟩
        have e1 : 3 * (b + 2) - 1 = 3 * (b + 1) + 2 := by omega
        have e3 : 3 * (b + 2) - 3 = 3 * (b + 1) := by omega
        have e4 : 3 * (b + 2) - 4 = 3 * b + 2 := by omega
        rw [e1, e3, e4, HF0 (b + 2), HF2 (b + 1), HF0 (b + 1), HF2 b]
        push_cast
        ring
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
        have e1 : 3 * (b + 1) + 1 - 1 = 3 * (b + 1) := by omega
        have e3 : 3 * (b + 1) + 1 - 3 = 3 * b + 1 := by omega
        have e4 : 3 * (b + 1) + 1 - 4 = 3 * b := by omega
        rw [e1, e3, e4, HF1 (b + 1), HF0 (b + 1), HF1 b, HF0 b]
        push_cast
        ring
      · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
        have e1 : 3 * (b + 1) + 2 - 1 = 3 * (b + 1) + 1 := by omega
        have e3 : 3 * (b + 1) + 2 - 3 = 3 * b + 2 := by omega
        have e4 : 3 * (b + 1) + 2 - 4 = 3 * b + 1 := by omega
        rw [e1, e3, e4, HF2 (b + 1), HF1 (b + 1), HF2 b, HF1 b]
        push_cast
        ring
  have hround : SequenceMachineLib.roundAway (5 * ((n : ℚ) / 3)) =
      ⌊5 * ((n : ℚ) / 3) + 1 / 2⌋ := by
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
  have hcancel : n + 1 - 1 = n := by omega
  simp only [A047206.P3391332381686817400.a, A047206,
    A047206.P5264832210253127635.a, SequenceMachineLib.memo_apply]
  rw [hround, hx, hcancel, key n]
  ring

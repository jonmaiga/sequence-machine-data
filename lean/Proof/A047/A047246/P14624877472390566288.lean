import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(3, n)/2+n-1)` -/
theorem A047246.P14624877472390566288.correct : A047246.P14624877472390566288.Spec := by
  intro n
  have hodd0 : ∀ y : ℕ, y % 2 = 1 → Nat.testBit y 0 = true := by
    intro y hy
    simp [Nat.testBit, Nat.bodd, hy]
  have hshift : ∀ (x i : ℕ), Nat.testBit x (Nat.succ (Nat.succ i)) = Nat.testBit (x / 4) i := by
    intro x i
    have e : x / 4 = (x / 2) / 2 := by omega
    rw [e, Nat.testBit_div_two, Nat.testBit_div_two]
  have hlor : ∀ m : ℕ, Nat.lor 3 m = 4 * (m / 4) + 3 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h3 : Nat.testBit 3 Nat.zero = true := hodd0 3 (by norm_num)
      have hr : Nat.testBit (4 * (m / 4) + 3) Nat.zero = true := hodd0 _ (by omega)
      simp [Nat.testBit_lor, h3, hr]
    | succ i =>
      cases i with
      | zero =>
        have h3 : Nat.testBit 3 (Nat.succ Nat.zero) = true := by
          have h := hodd0 (3 / 2) (by norm_num)
          rwa [Nat.testBit_div_two] at h
        have hr : Nat.testBit (4 * (m / 4) + 3) (Nat.succ Nat.zero) = true := by
          have h := hodd0 ((4 * (m / 4) + 3) / 2) (by omega)
          rwa [Nat.testBit_div_two] at h
        simp [Nat.testBit_lor, h3, hr]
      | succ i =>
        have h3 : Nat.testBit 3 (Nat.succ (Nat.succ i)) = false := by
          rw [hshift]
          simp
        have ha := hshift m i
        have hb := hshift (4 * (m / 4) + 3) i
        have e4 : (4 * (m / 4) + 3) / 4 = m / 4 := by omega
        rw [e4] at hb
        simp [Nat.testBit_lor, h3, ha, hb]
  have hfloor : ∀ m : ℕ, P14624877472390566288.a m = ((m + 2 * (m / 4) : ℕ) : ℤ) := by
    intro m
    simp only [P14624877472390566288.a, SequenceMachineLib.memo_apply, hlor m]
    generalize hq : m / 4 = q
    have heq : ((4 * q + 3 : ℕ) : ℚ) / 2 + ((m : ℤ) - 1 : ℚ) =
        ((m + 2 * q : ℕ) : ℚ) + 1 / 2 := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hb0 : A047246.P8842605921146798613.a 0 = 0 := by
    simp only [A047246.P8842605921146798613.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hb1 : A047246.P8842605921146798613.a 1 = 1 := by
    simp only [A047246.P8842605921146798613.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hb2 : A047246.P8842605921146798613.a 2 = 2 := by
    simp only [A047246.P8842605921146798613.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hb3 : A047246.P8842605921146798613.a 3 = 3 := by
    simp only [A047246.P8842605921146798613.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    rfl
  have hrec : ∀ m : ℕ, 4 ≤ m →
      A047246.P8842605921146798613.a m = A047246.P8842605921146798613.a (m - 4) + 6 := by
    intro m hm
    simp only [A047246.P8842605921146798613.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 4 < m by omega]
  have hbform : ∀ m : ℕ, A047246.P8842605921146798613.a m = m + 2 * (m / 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hb0]
        · rw [hb1]
        · rw [hb2]
        · rw [hb3]
      · have hm4 : 4 ≤ m := by omega
        rw [hrec m hm4, IH (m - 4) (by omega)]
        omega
  rw [hfloor n]
  simp only [A047246]
  rw [show n + 1 - 1 = n by omega, hbform n]

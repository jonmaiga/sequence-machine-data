import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 2*n)-ceil(n/4)` -/
theorem A047294.P3242104180382013498.correct : A047294.P3242104180382013498.Spec := by
  intro n
  have hx : Nat.xor 1 (2 * n) = 2 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * n) (i + 1) = Nat.testBit n i := by
        rw [Nat.testBit_succ, show (2 * n) / 2 = n by omega]
      have ht2 : Nat.testBit (2 * n + 1) (i + 1) = Nat.testBit n i := by
        rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hceil : ∀ m : ℕ, ⌈(m : ℚ) / 4⌉ = (((m + 3) / 4 : ℕ) : ℤ) := by
    intro m
    rw [Int.ceil_eq_iff]
    have hlo : 4 * ((m + 3) / 4) ≤ m + 3 := Nat.mul_div_le _ _
    have hmle : m ≤ 4 * ((m + 3) / 4) := by omega
    have hloQ : (4 : ℚ) * ((((m + 3) / 4 : ℕ) : ℤ) : ℚ) ≤ (m : ℚ) + 3 := by
      exact_mod_cast hlo
    have hmleQ : (m : ℚ) ≤ (4 : ℚ) * ((((m + 3) / 4 : ℕ) : ℤ) : ℚ) := by
      exact_mod_cast hmle
    constructor <;> linarith
  have key : ∀ k : ℕ, SequenceMachineLib.rec [1, 2, 4, 6, 8]
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k =
      (2 * (k : ℤ) + 1) - ⌈(k : ℚ) / 4⌉ := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 5
    · interval_cases k <;> rw [hceil] <;> simp [SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      have hlen : ([1, 2, 4, 6, 8] : List ℤ).length ≤ k := by simpa using hk5
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
      rw [ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega),
        hceil k, hceil (k - 1), hceil (k - 4), hceil (k - 5)]
      omega
  simp only [P3242104180382013498.a, A047294,
    A047294.P7003508793639367296.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hx, key n]
  push_cast
  ring

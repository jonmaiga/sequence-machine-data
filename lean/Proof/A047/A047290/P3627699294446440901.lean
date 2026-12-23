import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(1, 2*n)+(n+2)/3)` -/
theorem A047290.P3627699294446440901.correct : A047290.P3627699294446440901.Spec := by
  intro n
  have hlor : ∀ m : ℕ, Nat.lor 1 (2 * m) = 2 * m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have e1 : (2 * m) / 2 = m := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      have h1 : Nat.testBit 1 (i + 1) = false := by
        rw [← Nat.testBit_div_two]
        simp
      have ha : Nat.testBit (2 * m) (i + 1) = Nat.testBit m i := by
        rw [← Nat.testBit_div_two, e1]
      have hb : Nat.testBit (2 * m + 1) (i + 1) = Nat.testBit m i := by
        rw [← Nat.testBit_div_two, e2]
      simp [Nat.testBit_lor, h1, ha, hb]
  have hf : ∀ m : ℕ, P3627699294446440901.a m =
      ((2 * m + 1 + (m + 2) / 3 : ℕ) : ℤ) := by
    intro m
    simp only [P3627699294446440901.a, SequenceMachineLib.memo_apply, hlor m]
    set q := (m + 2) / 3 with hq
    set r := (m + 2) % 3 with hrdef
    have hNat : 3 * q + r = m + 2 := by
      rw [hq, hrdef]
      omega
    have hr_lt : r < 3 := by
      rw [hrdef]
      omega
    have hQ : 3 * (q : ℚ) + (r : ℚ) = (m : ℚ) + 2 := by
      exact_mod_cast hNat
    have hrQlt : (r : ℚ) < 3 := by exact_mod_cast hr_lt
    have hrQ0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg _
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have key : ∀ n : ℕ,
      SequenceMachineLib.rec ([1, 4, 6, 8] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
        ((2 * n + 1 + (n + 2) / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hlt : n < 4
      · have hlen : n < ([1, 4, 6, 8] : List ℤ).length := by
          show n < 4
          exact hlt
        rw [SequenceMachineLib.rec_of_lt _ _ hlen]
        interval_cases n <;> norm_num
      · have hge : 4 ≤ n := by omega
        have h1 : n - 1 < n := by omega
        have h2 : n - 3 < n := by omega
        have h3 : n - 4 < n := by omega
        have hlen : ([1, 4, 6, 8] : List ℤ).length ≤ n := by
          show 4 ≤ n
          exact hge
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only
        rw [if_pos h1, if_pos h2, if_pos h3, ih (n - 1) h1, ih (n - 3) h2,
          ih (n - 4) h3]
        omega
  rw [hf n]
  exact (key n).symm

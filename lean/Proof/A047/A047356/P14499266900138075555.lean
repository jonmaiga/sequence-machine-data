import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(1, 7*n)/2)` -/
theorem A047356.P14499266900138075555.correct : A047356.P14499266900138075555.Spec := by
  intro n
  have hb0 : A047356.P11937709800670156664.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (show 0 < [1].length by norm_num)
    simpa [A047356.P11937709800670156664.a] using h
  have hb : ∀ m, 1 ≤ m → A047356.P11937709800670156664.a m =
      (7 * (m + 1) : ℤ) - A047356.P11937709800670156664.a (m - 1) - 10 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (show [1].length ≤ m by simpa using hm)
    simp only [A047356.P11937709800670156664.a]
    rw [h]
    simp [show m - 1 < m by omega]
  have key : ∀ k, A047356.P11937709800670156664.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      A047356.P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      have h1 := hb 1 (by norm_num)
      rw [hb0] at h1
      constructor
      · simpa using hb0
      · have h1' : A047356.P11937709800670156664.a 1 = 3 := by omega
        simpa using h1'
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have heven : A047356.P11937709800670156664.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have hrec := hb (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih2] at hrec
        push_cast at hrec ⊢
        omega
      have hodd : A047356.P11937709800670156664.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have hrec := hb (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, heven] at hrec
        push_cast at hrec ⊢
        omega
      exact ⟨heven, hodd⟩
  have hx_even : ∀ k, Nat.xor 1 (14 * k) = 14 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (14 * k) (i + 1) = Nat.testBit (7 * k) i := by
        rw [Nat.testBit_succ, show (14 * k) / 2 = 7 * k by omega]
      have ht2 : Nat.testBit (14 * k + 1) (i + 1) = Nat.testBit (7 * k) i := by
        rw [Nat.testBit_succ, show (14 * k + 1) / 2 = 7 * k by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hx_odd : ∀ k, Nat.xor 1 (14 * k + 7) = 14 * k + 6 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (14 * k + 7) (i + 1) = Nat.testBit (7 * k + 3) i := by
        rw [Nat.testBit_succ, show (14 * k + 7) / 2 = 7 * k + 3 by omega]
      have ht2 : Nat.testBit (14 * k + 6) (i + 1) = Nat.testBit (7 * k + 3) i := by
        rw [Nat.testBit_succ, show (14 * k + 6) / 2 = 7 * k + 3 by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have hn2 : n = 2 * k := by omega
    subst hn2
    obtain ⟨hk1, _⟩ := key k
    have hA : A047356 (2 * k + 1) =
        A047356.P11937709800670156664.a (2 * k) := by
      simp [A047356]
    simp only [P14499266900138075555.a, SequenceMachineLib.memo_apply]
    rw [hA, hk1, show 7 * (2 * k) = 14 * k by ring, hx_even k]
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · obtain ⟨k, hk⟩ := hn
    subst hk
    obtain ⟨_, hk2⟩ := key k
    have hA : A047356 (2 * k + 1 + 1) =
        A047356.P11937709800670156664.a (2 * k + 1) := by
      simp [A047356]
    simp only [P14499266900138075555.a, SequenceMachineLib.memo_apply]
    rw [hA, hk2, show 7 * (2 * k + 1) = 14 * k + 7 by ring, hx_odd k]
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

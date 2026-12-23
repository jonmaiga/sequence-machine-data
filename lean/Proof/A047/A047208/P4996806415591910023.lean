import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(xor(1, n+1)/2+2*n)` -/
theorem A047208.P4996806415591910023.correct : A047208.P4996806415591910023.Spec := by
  intro n
  have hx_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    show (1 ^^^ (2 * k)) = 2 * k + 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      have s1 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hx_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    show (1 ^^^ (2 * k + 1)) = 2 * k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, h1, h2] <;> first | rfl | omega | simp_all
    | succ j =>
      have d1 : (2 * k + 1) / 2 = k := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have s1 : (2 * k + 1) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have s2 : (2 * k) >>> 1 = k := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have h10 : Nat.testBit 1 (j + 1) = false := by
        simp [Nat.testBit_succ]
      rw [Nat.testBit_xor, h10]
      simp only [Bool.false_xor, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, pow_one, s1, s2, d1, d2]
  have hA : ∀ m : ℕ, A047208 (m + 1) =
      (A047208.P14497428806713299572.a m : ℤ) := by
    intro m
    simp [A047208]
  have hrec : ∀ m : ℕ, 2 ≤ m →
      A047208.P14497428806713299572.a m =
        A047208.P14497428806713299572.a (m - 2) + 5 := by
    intro m hm
    have hlen : ([0, 4] : List ℕ).length = 2 := rfl
    have hstep := SequenceMachineLib.rec_of_le ([0, 4] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := m) (by omega)
    show SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) m =
      SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) (m - 2) + 5
    rw [hstep]
    have hlt : m - 2 < m := by omega
    simp [hlt]
  have h0 : A047208.P14497428806713299572.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) 0 = 0
    rw [SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5)
      (n := 0) (by decide)] <;> simp
  have h1 : A047208.P14497428806713299572.a 1 = 4 := by
    show SequenceMachineLib.rec ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5) 1 = 4
    rw [SequenceMachineLib.rec_of_lt ([0, 4] : List ℕ) (fun n a => a (n - 2) + 5)
      (n := 1) (by decide)] <;> simp
  have hb : ∀ k : ℕ, A047208.P14497428806713299572.a (2 * k) = 5 * k ∧
      A047208.P14497428806713299572.a (2 * k + 1) = 5 * k + 4 := by
    intro k
    induction k with
    | zero => simp [h0, h1]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hev := hrec (2 * (k + 1)) (by omega)
      have hodd := hrec (2 * (k + 1) + 1) (by omega)
      have e1 : 2 * (k + 1) - 2 = 2 * k := by omega
      have e2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      rw [e1, ih1] at hev
      rw [e2, ih2] at hodd
      constructor
      · rw [hev]; omega
      · rw [hodd]; omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    rw [hA, (hb k).1]
    simp only [A047208.P4996806415591910023.a, SequenceMachineLib.memo_apply]
    rw [hx_odd k]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    · exfalso
      apply hnn
      positivity
  · subst hk
    rw [hA, (hb k).2]
    simp only [A047208.P4996806415591910023.a, SequenceMachineLib.memo_apply]
    have hm : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hm, hx_even (k + 1)]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    · exfalso
      apply hnn
      positivity

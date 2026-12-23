import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(2*xor(1, 7*n)/4)` -/
theorem A047356.P15933419524617484652.correct : A047356.P15933419524617484652.Spec := by
  intro n
  have hb0 : A047356.P11937709800670156664.a 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt [(1 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (show (0 : ℕ) < [(1 : ℤ)].length by simp)
    simp at h0
    exact h0
  have hrec : ∀ n : ℕ, 1 ≤ n →
      A047356.P11937709800670156664.a n =
        (7 * (n + 1) : ℤ) - A047356.P11937709800670156664.a (n - 1) - 10 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (show [(1 : ℤ)].length ≤ n by simp; exact hn)
    have hlt : n - 1 < n := by omega
    simp only [hlt, if_true] at h
    exact h
  have key : ∀ k : ℕ,
      A047356.P11937709800670156664.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      A047356.P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · have hb1 : A047356.P11937709800670156664.a 1 = 3 := by
          have h1 := hrec 1 (by norm_num)
          rw [show (1 : ℕ) - 1 = 0 by norm_num, hb0] at h1
          omega
        simpa using hb1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have he : A047356.P11937709800670156664.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih1] at h
        push_cast at h ⊢
        omega
      have ho : A047356.P11937709800670156664.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, he] at h
        push_cast at h ⊢
        omega
      exact ⟨he, ho⟩
  have hx_even : ∀ t : ℕ, Nat.xor 1 (2 * t) = 2 * t + 1 := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * t) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t) / 2 = t by omega]
      have ht2 : Nat.testBit (2 * t + 1) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  have hx_odd : ∀ t : ℕ, Nat.xor 1 (2 * t + 1) = 2 * t := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor]
      omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * t + 1) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t + 1) / 2 = t by omega]
      have ht2 : Nat.testBit (2 * t) (i + 1) = Nat.testBit t i := by
        rw [Nat.testBit_succ, show (2 * t) / 2 = t by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    have hx : Nat.xor 1 (7 * n) = 2 * (7 * k) + 1 := by
      have h7 : 7 * n = 2 * (7 * k) := by rw [hn]; ring
      rw [h7]
      exact hx_even (7 * k)
    have hb : A047356.P11937709800670156664.a n = 7 * (k : ℤ) + 1 := by
      rw [hn]
      exact (key k).1
    simp only [P15933419524617484652.a, A047356,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hb, hx]
    unfold SequenceMachineLib.roundAway
    have hnn : (0 : ℚ) ≤ 2 * (((2 * (7 * k) + 1 : ℕ) : ℚ) / 4) := by positivity
    rw [if_pos hnn]
    have harg : 2 * (((2 * (7 * k) + 1 : ℕ) : ℚ) / 4) + 1 / 2 =
        ((7 * k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [harg, Int.floor_natCast]
    push_cast
    ring
  · have hx : Nat.xor 1 (7 * n) = 2 * (7 * k + 3) := by
      have h7 : 7 * n = 2 * (7 * k + 3) + 1 := by rw [hk]; ring
      rw [h7]
      exact hx_odd (7 * k + 3)
    have hb : A047356.P11937709800670156664.a n = 7 * (k : ℤ) + 3 := by
      rw [hk]
      exact (key k).2
    simp only [P15933419524617484652.a, A047356,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hb, hx]
    unfold SequenceMachineLib.roundAway
    have hnn : (0 : ℚ) ≤ 2 * (((2 * (7 * k + 3) : ℕ) : ℚ) / 4) := by positivity
    rw [if_pos hnn]
    have harg : 2 * (((2 * (7 * k + 3) : ℕ) : ℚ) / 4) + 1 / 2 =
        ((7 * k + 3 : ℕ) : ℚ) + 1 / 2 := by push_cast; ring
    rw [harg]
    have hfloor : ⌊((7 * k + 3 : ℕ) : ℚ) + 1 / 2⌋ = ((7 * k + 3 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    push_cast
    ring

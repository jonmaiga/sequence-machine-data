import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(2*n+1-xor(2, n)/4)` -/
theorem A047324.P2873985194002148185.correct : A047324.P2873985194002148185.Spec := by
  intro n
  have hxorshift : ∀ k b : ℕ, b < 4 → Nat.xor (4 * k) b = 4 * k + b := by
    intro k b hb
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit ((4 * k) ^^^ b) i = Nat.testBit (4 * k + b) i
    rw [Nat.testBit_xor]
    by_cases hi : i < 2
    · obtain ⟨M, h4eq, hMeven⟩ : ∃ M, 4 * k = 2 ^ i * M ∧ M % 2 = 0 := by
        refine ⟨2 ^ (2 - i) * k, ?_, ?_⟩
        · have hpow : (2 : ℕ) ^ 2 = 2 ^ i * 2 ^ (2 - i) := by
            rw [← pow_add]
            congr 1
            omega
          calc 4 * k = 2 ^ 2 * k := by norm_num
            _ = (2 ^ i * 2 ^ (2 - i)) * k := by rw [hpow]
            _ = 2 ^ i * (2 ^ (2 - i) * k) := by ring
        · obtain ⟨t, ht⟩ : ∃ t, 2 - i = t + 1 := ⟨2 - i - 1, by omega⟩
          rw [ht, pow_succ]
          rw [show (2 ^ t * 2) * k = 2 * (2 ^ t * k) by ring]
          omega
      have hdpos : 0 < (2 : ℕ) ^ i := by positivity
      have hdiv4 : (4 * k) / 2 ^ i = M := by
        rw [h4eq]
        exact Nat.mul_div_cancel_left M hdpos
      have hdivsum : (4 * k + b) / 2 ^ i = M + b / 2 ^ i := by
        rw [h4eq, Nat.add_comm (2 ^ i * M) b, Nat.add_mul_div_left b M hdpos,
          Nat.add_comm (b / 2 ^ i) M]
      have hm4 : ((4 * k) / 2 ^ i) % 2 = 0 := by
        rw [hdiv4]
        exact hMeven
      have hmsum : ((4 * k + b) / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
        rw [hdivsum]
        omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hm4, hmsum]
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + j := ⟨i - 2, by omega⟩
      have hbtest : Nat.testBit b (2 + j) = false := by
        have hb2 : b >>> 2 = 0 := by
          rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 2 = 4 by norm_num]
          omega
        rw [← Nat.testBit_shiftRight, hb2]
        simp
      have h4test : Nat.testBit (4 * k) (2 + j) = Nat.testBit k j := by
        have e : 4 * k = k <<< 2 := by
          rw [Nat.shiftLeft_eq]
          ring
        rw [e]
        simp [Nat.testBit_shiftLeft]
      have hsumtest : Nat.testBit (4 * k + b) (2 + j) = Nat.testBit k j := by
        rw [← Nat.testBit_shiftRight]
        have hs : (4 * k + b) >>> 2 = k := by
          rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 2 = 4 by norm_num]
          omega
        rw [hs]
      rw [hbtest, h4test, hsumtest]
      simp
  have hx0 : ∀ k : ℕ, Nat.xor 2 (4 * k) = 4 * k + 2 := by
    intro k
    show ((2 : ℕ) ^^^ (4 * k)) = 4 * k + 2
    rw [Nat.xor_comm]
    exact hxorshift k 2 (by norm_num)
  have hx1 : ∀ k : ℕ, Nat.xor 2 (4 * k + 1) = 4 * k + 3 := by
    intro k
    have h1 : ((4 * k) ^^^ (1 : ℕ)) = 4 * k + 1 := hxorshift k 1 (by norm_num)
    show ((2 : ℕ) ^^^ (4 * k + 1)) = 4 * k + 3
    rw [← h1, ← Nat.xor_assoc, Nat.xor_comm (2 : ℕ) (4 * k), Nat.xor_assoc,
      show ((2 : ℕ) ^^^ 1) = 3 by decide]
    exact hxorshift k 3 (by norm_num)
  have hx2 : ∀ k : ℕ, Nat.xor 2 (4 * k + 2) = 4 * k := by
    intro k
    have h1 : ((4 * k) ^^^ (2 : ℕ)) = 4 * k + 2 := hxorshift k 2 (by norm_num)
    show ((2 : ℕ) ^^^ (4 * k + 2)) = 4 * k
    rw [← h1, ← Nat.xor_assoc, Nat.xor_comm (2 : ℕ) (4 * k), Nat.xor_assoc,
      show ((2 : ℕ) ^^^ 2) = 0 by decide]
    simpa using hxorshift k 0 (by norm_num)
  have hx3 : ∀ k : ℕ, Nat.xor 2 (4 * k + 3) = 4 * k + 1 := by
    intro k
    have h1 : ((4 * k) ^^^ (3 : ℕ)) = 4 * k + 3 := hxorshift k 3 (by norm_num)
    show ((2 : ℕ) ^^^ (4 * k + 3)) = 4 * k + 1
    rw [← h1, ← Nat.xor_assoc, Nat.xor_comm (2 : ℕ) (4 * k), Nat.xor_assoc,
      show ((2 : ℕ) ^^^ 3) = 1 by decide]
    exact hxorshift k 1 (by norm_num)
  have hf0 : ∀ k : ℕ, A047324.P2873985194002148185.a (4 * k) = 7 * (k : ℤ) := by
    intro k
    simp only [A047324.P2873985194002148185.a, SequenceMachineLib.memo_apply]
    rw [hx0 k, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf1 : ∀ k : ℕ, A047324.P2873985194002148185.a (4 * k + 1) = 7 * (k : ℤ) + 2 := by
    intro k
    simp only [A047324.P2873985194002148185.a, SequenceMachineLib.memo_apply]
    rw [hx1 k, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf2 : ∀ k : ℕ, A047324.P2873985194002148185.a (4 * k + 2) = 7 * (k : ℤ) + 5 := by
    intro k
    simp only [A047324.P2873985194002148185.a, SequenceMachineLib.memo_apply]
    rw [hx2 k, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hf3 : ∀ k : ℕ, A047324.P2873985194002148185.a (4 * k + 3) = 7 * (k : ℤ) + 6 := by
    intro k
    simp only [A047324.P2873985194002148185.a, SequenceMachineLib.memo_apply]
    rw [hx3 k, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hB0 : A047324.P9945342899433440755.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hB1 : A047324.P9945342899433440755.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hB2 : A047324.P9945342899433440755.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hB3 : A047324.P9945342899433440755.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hB4 : A047324.P9945342899433440755.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [A047324.P9945342899433440755.a] using h
  have hF0 : A047324.P2873985194002148185.a 0 = 0 := by simpa using hf0 0
  have hF1 : A047324.P2873985194002148185.a 1 = 2 := by simpa using hf1 0
  have hF2 : A047324.P2873985194002148185.a 2 = 5 := by simpa using hf2 0
  have hF3 : A047324.P2873985194002148185.a 3 = 6 := by simpa using hf3 0
  have hF4 : A047324.P2873985194002148185.a 4 = 7 := by simpa using hf0 1
  have hrecB : ∀ m : ℕ, 5 ≤ m →
      A047324.P9945342899433440755.a m =
        A047324.P9945342899433440755.a (m - 1) +
          A047324.P9945342899433440755.a (m - 4) -
          A047324.P9945342899433440755.a (m - 5) := by
    intro m hm
    have h1 : m - 1 < m := by omega
    have h4 : m - 4 < m := by omega
    have h5 : m - 5 < m := by omega
    simp only [A047324.P9945342899433440755.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    dsimp only
    rw [if_pos h1, if_pos h4, if_pos h5]
  have key : ∀ m : ℕ,
      A047324.P9945342899433440755.a m = A047324.P2873985194002148185.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> simp [hB0, hB1, hB2, hB3, hB4, hF0, hF1, hF2, hF3, hF4]
      · have hrec := hrecB m (by omega)
        rw [hrec, ih (m - 1) (by omega), ih (m - 4) (by omega), ih (m - 5) (by omega)]
        obtain ⟨k, r, rfl, hr⟩ : ∃ k r : ℕ, m = 4 * k + r ∧ r < 4 :=
          ⟨m / 4, m % 4, (Nat.div_add_mod m 4).symm, Nat.mod_lt _ (by norm_num)⟩
        interval_cases r
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
          simp only [Nat.add_zero]
          have e1 : 4 * (k' + 2) - 1 = 4 * (k' + 1) + 3 := by omega
          have e4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
          have e5 : 4 * (k' + 2) - 5 = 4 * k' + 3 := by omega
          rw [e1, e4, e5, hf3 (k' + 1), hf0 (k' + 1), hf3 k', hf0 (k' + 2)]
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 1 - 1 = 4 * (k' + 1) := by omega
          have e4 : 4 * (k' + 1) + 1 - 4 = 4 * k' + 1 := by omega
          have e5 : 4 * (k' + 1) + 1 - 5 = 4 * k' := by omega
          rw [e1, e4, e5, hf0 (k' + 1), hf1 k', hf0 k', hf1 (k' + 1)]
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 2 - 1 = 4 * (k' + 1) + 1 := by omega
          have e4 : 4 * (k' + 1) + 2 - 4 = 4 * k' + 2 := by omega
          have e5 : 4 * (k' + 1) + 2 - 5 = 4 * k' + 1 := by omega
          rw [e1, e4, e5, hf1 (k' + 1), hf2 k', hf1 k', hf2 (k' + 1)]
          push_cast
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have e1 : 4 * (k' + 1) + 3 - 1 = 4 * (k' + 1) + 2 := by omega
          have e4 : 4 * (k' + 1) + 3 - 4 = 4 * k' + 3 := by omega
          have e5 : 4 * (k' + 1) + 3 - 5 = 4 * k' + 2 := by omega
          rw [e1, e4, e5, hf2 (k' + 1), hf3 k', hf2 k', hf3 (k' + 1)]
          push_cast
          ring
  simp only [A047324, Nat.add_sub_cancel]
  exact (key n).symm

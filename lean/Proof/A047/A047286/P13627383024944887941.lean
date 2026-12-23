import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(xor(2, 7*n)/4)` -/
theorem A047286.P13627383024944887941.correct : A047286.P13627383024944887941.Spec := by
  show ∀ n, P13627383024944887941.a n = A047286 (n + 1)
  intro n
  have key : ∀ A B : ℕ, B < 4 → Nat.xor 2 (4 * A + B) = 4 * A + Nat.xor 2 B := by
    intro A B hB
    have testBit_eq : ∀ n i : ℕ, Nat.testBit n i = ((n / 2 ^ i % 2) == 1) := by
      intro n i
      simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow]
    have hxor_testBit : ∀ m n k : ℕ,
        Nat.testBit (m ^^^ n) k = (Nat.testBit m k ^^ Nat.testBit n k) := by
      intro m n k
      first
        | exact Nat.testBit_xor m n k
        | exact Nat.xor_testBit m n k
        | simp [Nat.testBit_xor]
        | simp [Nat.xor_testBit]
        | simp
    have helper0 : ∀ A c : ℕ, Nat.testBit (4 * A + c) 0 = Nat.testBit c 0 := by
      intro A c
      rw [testBit_eq, testBit_eq]
      have hmod : (4 * A + c) % 2 = c % 2 := by omega
      simp [hmod]
    have helper1 : ∀ A c : ℕ, Nat.testBit (4 * A + c) 1 = Nat.testBit c 1 := by
      intro A c
      rw [testBit_eq, testBit_eq]
      have hmod : (4 * A + c) / 2 % 2 = c / 2 % 2 := by omega
      simp [hmod]
    have helper2 : ∀ (A c j : ℕ), c < 4 → Nat.testBit (4 * A + c) (j + 2) = Nat.testBit A j := by
      intro A c j hc
      rw [testBit_eq, testBit_eq]
      have hp : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by
        rw [pow_add]
        ring
      have hdiv : (4 * A + c) / (4 * 2 ^ j) = A / 2 ^ j := by
        rw [← Nat.div_div_eq_div_mul]
        have hd : (4 * A + c) / 4 = A := by omega
        rw [hd]
      rw [hp, hdiv]
    have hBxor : (2 ^^^ B) < 4 := by
      interval_cases B <;> decide
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (2 ^^^ (4 * A + B)) i =
      Nat.testBit (4 * A + (2 ^^^ B)) i
    rw [hxor_testBit]
    by_cases hi0 : i = 0
    · subst hi0
      have ht : Nat.testBit 2 0 = false := by decide
      rw [ht, helper0 A B, helper0 A (2 ^^^ B), hxor_testBit, ht]
    · by_cases hi1 : i = 1
      · subst hi1
        have ht : Nat.testBit 2 1 = true := by decide
        rw [ht, helper1 A B, helper1 A (2 ^^^ B), hxor_testBit, ht]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        have ht : Nat.testBit 2 (j + 2) = false := by
          rw [testBit_eq]
          have hp : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by
            rw [pow_add]
            ring
          have hpos : 0 < 2 ^ j := by positivity
          have hd : 2 / 2 ^ (j + 2) = 0 := by
            apply Nat.div_eq_of_lt
            rw [hp]
            omega
          simp [hd]
        rw [ht, helper2 A B j hB, helper2 A (2 ^^^ B) j hBxor]
        simp
  have he0 : ∀ q : ℕ, P13627383024944887941.a (4 * q) = 7 * (q : ℤ) + 1 := by
    intro q
    have hx : Nat.xor 2 (7 * (4 * q)) = 28 * q + 2 := by
      have e : 7 * (4 * q) = 4 * (7 * q) + 0 := by ring
      rw [e, key (7 * q) 0 (by norm_num), show Nat.xor 2 0 = 2 by decide]
      ring
    unfold P13627383024944887941.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have he1 : ∀ q : ℕ, P13627383024944887941.a (4 * q + 1) = 7 * (q : ℤ) + 2 := by
    intro q
    have hx : Nat.xor 2 (7 * (4 * q + 1)) = 28 * q + 5 := by
      have e : 7 * (4 * q + 1) = 4 * (7 * q + 1) + 3 := by ring
      rw [e, key (7 * q + 1) 3 (by norm_num), show Nat.xor 2 3 = 1 by decide]
      ring
    unfold P13627383024944887941.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have he2 : ∀ q : ℕ, P13627383024944887941.a (4 * q + 2) = 7 * (q : ℤ) + 3 := by
    intro q
    have hx : Nat.xor 2 (7 * (4 * q + 2)) = 28 * q + 12 := by
      have e : 7 * (4 * q + 2) = 4 * (7 * q + 3) + 2 := by ring
      rw [e, key (7 * q + 3) 2 (by norm_num), show Nat.xor 2 2 = 0 by decide]
      ring
    unfold P13627383024944887941.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have he3 : ∀ q : ℕ, P13627383024944887941.a (4 * q + 3) = 7 * (q : ℤ) + 6 := by
    intro q
    have hx : Nat.xor 2 (7 * (4 * q + 3)) = 28 * q + 23 := by
      have e : 7 * (4 * q + 3) = 4 * (7 * q + 5) + 1 := by ring
      rw [e, key (7 * q + 5) 1 (by norm_num), show Nat.xor 2 1 = 3 by decide]
      ring
    unfold P13627383024944887941.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hx, Int.ceil_eq_iff]
    constructor <;> push_cast <;> linarith
  have hbv0 : P13627383024944887941.a 0 = 1 := by simpa using he0 0
  have hbv1 : P13627383024944887941.a 1 = 2 := by simpa using he1 0
  have hbv2 : P13627383024944887941.a 2 = 3 := by simpa using he2 0
  have hbv3 : P13627383024944887941.a 3 = 6 := by simpa using he3 0
  have hbv4 : P13627383024944887941.a 4 = 8 := by simpa using he0 1
  have hc0 : P1797588909138045173.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (0 : ℕ) < [(1 : ℤ), 2, 3, 6, 8].length by norm_num)
    simpa [P1797588909138045173.a] using h
  have hc1 : P1797588909138045173.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (1 : ℕ) < [(1 : ℤ), 2, 3, 6, 8].length by norm_num)
    simpa [P1797588909138045173.a] using h
  have hc2 : P1797588909138045173.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (2 : ℕ) < [(1 : ℤ), 2, 3, 6, 8].length by norm_num)
    simpa [P1797588909138045173.a] using h
  have hc3 : P1797588909138045173.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (3 : ℕ) < [(1 : ℤ), 2, 3, 6, 8].length by norm_num)
    simpa [P1797588909138045173.a] using h
  have hc4 : P1797588909138045173.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (4 : ℕ) < [(1 : ℤ), 2, 3, 6, 8].length by norm_num)
    simpa [P1797588909138045173.a] using h
  have hb_rec : ∀ n : ℕ, 5 ≤ n → P13627383024944887941.a n = P13627383024944887941.a (n - 1) + P13627383024944887941.a (n - 4) - P13627383024944887941.a (n - 5) := by
    intro n hn
    have hex : ∃ q : ℕ, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 := by
      refine ⟨n / 4, ?_⟩
      omega
    obtain ⟨q, rfl | rfl | rfl | rfl⟩ := hex
    · have e1 : 4 * q - 1 = 4 * (q - 1) + 3 := by omega
      have e2 : 4 * q - 4 = 4 * (q - 1) := by omega
      have e3 : 4 * q - 5 = 4 * (q - 2) + 3 := by omega
      rw [e1, e2, e3, he0 q, he3 (q - 1), he0 (q - 1), he3 (q - 2)]
      have c1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        norm_num
      have c2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ q by omega)]
        norm_num
      rw [c1, c2]
      ring
    · have e1 : 4 * q + 1 - 1 = 4 * q := by omega
      have e2 : 4 * q + 1 - 4 = 4 * (q - 1) + 1 := by omega
      have e3 : 4 * q + 1 - 5 = 4 * (q - 1) := by omega
      rw [e1, e2, e3, he1 q, he0 q, he1 (q - 1), he0 (q - 1)]
      have c1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        norm_num
      rw [c1]
      ring
    · have e1 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      have e2 : 4 * q + 2 - 4 = 4 * (q - 1) + 2 := by omega
      have e3 : 4 * q + 2 - 5 = 4 * (q - 1) + 1 := by omega
      rw [e1, e2, e3, he2 q, he1 q, he2 (q - 1), he1 (q - 1)]
      have c1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        norm_num
      rw [c1]
      ring
    · have e1 : 4 * q + 3 - 1 = 4 * q + 2 := by omega
      have e2 : 4 * q + 3 - 4 = 4 * (q - 1) + 3 := by omega
      have e3 : 4 * q + 3 - 5 = 4 * (q - 1) + 2 := by omega
      rw [e1, e2, e3, he3 q, he2 q, he3 (q - 1), he2 (q - 1)]
      have c1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        norm_num
      rw [c1]
      ring
  have hc_rec : ∀ n : ℕ, 5 ≤ n → P1797588909138045173.a n = P1797588909138045173.a (n - 1) + P1797588909138045173.a (n - 4) - P1797588909138045173.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 3, 6, 8] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    simpa [P1797588909138045173.a, h1, h4, h5] using h
  have key_eq : ∀ n : ℕ, P13627383024944887941.a n = P1797588909138045173.a n := by
    intro n
    refine Nat.strong_induction_on n (fun n IH => ?_)
    by_cases hn : n < 5
    · interval_cases n <;> simp [hbv0, hbv1, hbv2, hbv3, hbv4, hc0, hc1, hc2, hc3, hc4]
    · have hn5 : 5 ≤ n := by omega
      rw [hb_rec n hn5, hc_rec n hn5, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
  rw [key_eq n]
  simp [A047286]

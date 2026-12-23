import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(2*n, (n^6)%3)` -/
theorem A047271.P10852875882963499295.correct : A047271.P10852875882963499295.Spec := by
  have hlor0 : ∀ k : ℕ, Nat.lor (2 * k) 0 = 2 * k := by
    intro k
    simp
  have hlor1 : ∀ k : ℕ, Nat.lor (2 * k) 1 = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change (((2 * k) ||| (1 : ℕ)).testBit i) = (2 * k + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have e1 : (2 * k) % 2 = 0 := by omega
        have e2 : (2 * k + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, e1, e2]
    | succ i =>
        have h0 : (2 * k) / 2 = k := by omega
        have h1 : (1 : ℕ) / 2 = 0 := rfl
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [Nat.testBit_succ, h0, h1, h2]
        simp
  have hpow : ∀ k : ℕ, k ^ 6 % 3 = if k % 3 = 0 then 0 else 1 := by
    intro k
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
      omega
    rcases hk with h | h | h <;> rw [Nat.pow_mod, h] <;> decide
  have hb : ∀ k : ℕ, ((A047271.P10852875882963499295.a k : ℕ) : ℤ) =
      2 * (k : ℤ) + (if k % 3 = 0 then 0 else 1) := by
    intro k
    simp only [A047271.P10852875882963499295.a, SequenceMachineLib.memo_apply]
    rw [hpow k]
    by_cases hk : k % 3 = 0
    · rw [if_pos hk, if_pos hk, hlor0]
      push_cast
      ring
    · rw [if_neg hk, if_neg hk, hlor1]
      push_cast
      ring
  have hR0 : A047271.P4758711387469422698.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (n := 0) ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simp only [A047271.P4758711387469422698.a]
    rw [h] <;> rfl
  have hR1 : A047271.P4758711387469422698.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (n := 1) ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simp only [A047271.P4758711387469422698.a]
    rw [h] <;> rfl
  have hR2 : A047271.P4758711387469422698.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (n := 2) ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simp only [A047271.P4758711387469422698.a]
    rw [h] <;> rfl
  have hR3 : A047271.P4758711387469422698.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (n := 3) ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
    simp only [A047271.P4758711387469422698.a]
    rw [h] <;> rfl
  have hrec : ∀ n : ℕ, 4 ≤ n →
      A047271.P4758711387469422698.a n =
        A047271.P4758711387469422698.a (n - 1) +
          A047271.P4758711387469422698.a (n - 3) -
            A047271.P4758711387469422698.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (n := n) ([0, 3, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (by show (4 : ℕ) ≤ n; omega)
    simp only [A047271.P4758711387469422698.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have aux : ∀ N n : ℕ, n < N →
      ((A047271.P10852875882963499295.a n : ℕ) : ℤ) =
        A047271.P4758711387469422698.a n := by
    intro N
    induction N with
    | zero =>
        intro n hn
        simp at hn
    | succ N ih =>
        intro n hn
        by_cases hn4 : n < 4
        · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [hb 0, hR0]; norm_num
          · rw [hb 1, hR1]; norm_num
          · rw [hb 2, hR2]; norm_num
          · rw [hb 3, hR3]; norm_num
        · have hn4' : 4 ≤ n := by omega
          rw [hb n, hrec n hn4', ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
            ← ih (n - 4) (by omega), hb (n - 1), hb (n - 3), hb (n - 4)]
          have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hmod with hm | hm | hm
          · have e1 : (n - 1) % 3 = 2 := by omega
            have e2 : (n - 3) % 3 = 0 := by omega
            have e3 : (n - 4) % 3 = 2 := by omega
            have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            have c2 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
            have c3 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
            rw [hm, e1, e2, e3, c1, c2, c3]
            norm_num
            ring
          · have e1 : (n - 1) % 3 = 0 := by omega
            have e2 : (n - 3) % 3 = 1 := by omega
            have e3 : (n - 4) % 3 = 0 := by omega
            have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            have c2 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
            have c3 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
            rw [hm, e1, e2, e3, c1, c2, c3]
            norm_num
            ring
          · have e1 : (n - 1) % 3 = 1 := by omega
            have e2 : (n - 3) % 3 = 2 := by omega
            have e3 : (n - 4) % 3 = 1 := by omega
            have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            have c2 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
            have c3 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
            rw [hm, e1, e2, e3, c1, c2, c3]
            norm_num
            ring
  intro n
  have hmain := aux (n + 1) n (by omega)
  exact hmain

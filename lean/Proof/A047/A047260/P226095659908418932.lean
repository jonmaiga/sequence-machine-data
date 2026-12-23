import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, n)+n+1]+n` -/
theorem A047260.P226095659908418932.correct : A047260.P226095659908418932.Spec := by
  intro n
  have hxor_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k) / 2 = k := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have hxor_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k + 1)).testBit i = (2 * k).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k) / 2 = k := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have hf1 : ∀ j : ℕ, P226095659908418932.f1 j = 4 * (j / 2) + 2 := by
    intro j
    simp only [P226095659908418932.f1, SequenceMachineLib.memo_apply]
    by_cases hj : j % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = 2 * k := ⟨j / 2, by omega⟩
      rw [hxor_even k]
      have hd : (2 * k) / 2 = k := by omega
      rw [hd]
      omega
    · have hj1 : j % 2 = 1 := by omega
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      rw [hxor_odd k]
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [hd]
      omega
  have hm_p : n < P226095659908418932.f1 (2 * ((n + 2) / 4)) := by
    rw [hf1]
    have hd : (2 * ((n + 2) / 4)) / 2 = (n + 2) / 4 := by omega
    rw [hd]
    omega
  have hm_not : ∀ j : ℕ, j < 2 * ((n + 2) / 4) →
      ¬ n < P226095659908418932.f1 j := by
    intro j hj hlt
    rw [hf1 j] at hlt
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ n < P226095659908418932.f1 j) →
      Nat.count (fun j => n < P226095659908418932.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ n < P226095659908418932.f1 j :=
          fun j hj => hk j (by omega)
        have hkk : ¬ n < P226095659908418932.f1 k := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => n < P226095659908418932.f1 j)
      (2 * ((n + 2) / 4)) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => n < P226095659908418932.f1 j) 0 =
      2 * ((n + 2) / 4) := by
    have h := Nat.nth_count (p := fun j => n < P226095659908418932.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha : P226095659908418932.a n = 2 * ((n + 2) / 4) + n := by
    simp only [P226095659908418932.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth]
  have hb : ∀ m : ℕ, P13222535487743843889.a m = 2 * ((m + 2) / 4) + m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        by_cases hm : m < 4
        · interval_cases m
          · have h0 : P13222535487743843889.a 0 = 0 := by
              have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 4, 5] : List ℕ)
                (fun n a => a (n - 4) + 6) 0 (by decide)
              simpa [P13222535487743843889.a] using h
            norm_num [h0]
          · have h1 : P13222535487743843889.a 1 = 1 := by
              have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 4, 5] : List ℕ)
                (fun n a => a (n - 4) + 6) 1 (by decide)
              simpa [P13222535487743843889.a] using h
            norm_num [h1]
          · have h2 : P13222535487743843889.a 2 = 4 := by
              have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 4, 5] : List ℕ)
                (fun n a => a (n - 4) + 6) 2 (by decide)
              simpa [P13222535487743843889.a] using h
            norm_num [h2]
          · have h3 : P13222535487743843889.a 3 = 5 := by
              have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 1, 4, 5] : List ℕ)
                (fun n a => a (n - 4) + 6) 3 (by decide)
              simpa [P13222535487743843889.a] using h
            norm_num [h3]
        · have hlen : 4 ≤ m := by omega
          have hstep := @SequenceMachineLib.rec_of_le ℕ _ ([0, 1, 4, 5] : List ℕ)
            (fun n a => a (n - 4) + 6) m (by simpa using hlen)
          have hrec : P13222535487743843889.a m =
              P13222535487743843889.a (m - 4) + 6 := by
            have hlt : m - 4 < m := by omega
            simpa [P13222535487743843889.a, hlt] using hstep
          have ih' := ih (m - 4) (by omega)
          rw [hrec, ih']
          omega
  have hnat : P226095659908418932.a n = P13222535487743843889.a n := by
    rw [ha, hb n]
  rw [hnat]
  simp [A047260]

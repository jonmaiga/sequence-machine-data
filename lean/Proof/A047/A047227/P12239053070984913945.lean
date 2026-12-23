import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, floor(n/2))+n` -/
theorem A047227.P12239053070984913945.correct : A047227.P12239053070984913945.Spec := by
  unfold A047227.P12239053070984913945.Spec
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_one_even : ∀ k : ℕ, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k) / 2 = k := by omega
      have d3 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, d3, hdiv_lor]
  have hlor_one_odd : ∀ k : ℕ, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (1 : ℕ) / 2 = 0 := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hint_lor_even : ∀ k : ℕ, Int.lor 1 (((2 * k : ℕ) : ℤ)) = (((2 * k : ℕ) : ℤ)) + 1 := by
    intro k
    have h2 := congrArg (fun s : ℕ => (s : ℤ)) (hlor_one_even k)
    first
      | exact h2
      | simpa using h2
      | simpa using hlor_one_even k
      | exact_mod_cast hlor_one_even k
  have hint_lor_odd : ∀ k : ℕ, Int.lor 1 (((2 * k + 1 : ℕ) : ℤ)) = (((2 * k + 1 : ℕ) : ℤ)) := by
    intro k
    have h2 := congrArg (fun s : ℕ => (s : ℤ)) (hlor_one_odd k)
    first
      | exact h2
      | simpa using h2
      | simpa using hlor_one_odd k
      | exact_mod_cast hlor_one_odd k
  have hf0 : ∀ k : ℕ, Int.lor 1 ⌊((4 * k : ℕ) : ℚ) / 2⌋ + ((4 * k : ℕ) : ℤ) = 6 * (k : ℤ) + 1 := by
    intro k
    have hfloor : ⌊((4 * k : ℕ) : ℚ) / 2⌋ = ((2 * k : ℕ) : ℤ) := by
      have hrat : ((4 * k : ℕ) : ℚ) / 2 = ((2 * k : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hrat]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfloor, hint_lor_even k]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, Int.lor 1 ⌊((4 * k + 1 : ℕ) : ℚ) / 2⌋ + ((4 * k + 1 : ℕ) : ℤ) = 6 * (k : ℤ) + 2 := by
    intro k
    have hfloor : ⌊((4 * k + 1 : ℕ) : ℚ) / 2⌋ = ((2 * k : ℕ) : ℤ) := by
      have hrat : ((4 * k + 1 : ℕ) : ℚ) / 2 = ((2 * k : ℕ) : ℚ) + 1 / 2 := by
        push_cast
        ring
      rw [hrat]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfloor, hint_lor_even k]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, Int.lor 1 ⌊((4 * k + 2 : ℕ) : ℚ) / 2⌋ + ((4 * k + 2 : ℕ) : ℤ) = 6 * (k : ℤ) + 3 := by
    intro k
    have hfloor : ⌊((4 * k + 2 : ℕ) : ℚ) / 2⌋ = ((2 * k + 1 : ℕ) : ℤ) := by
      have hrat : ((4 * k + 2 : ℕ) : ℚ) / 2 = ((2 * k + 1 : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hrat]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfloor, hint_lor_odd k]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, Int.lor 1 ⌊((4 * k + 3 : ℕ) : ℚ) / 2⌋ + ((4 * k + 3 : ℕ) : ℤ) = 6 * (k : ℤ) + 4 := by
    intro k
    have hfloor : ⌊((4 * k + 3 : ℕ) : ℚ) / 2⌋ = ((2 * k + 1 : ℕ) : ℤ) := by
      have hrat : ((4 * k + 3 : ℕ) : ℚ) / 2 = ((2 * k + 1 : ℕ) : ℚ) + 1 / 2 := by
        push_cast
        ring
      rw [hrat]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [hfloor, hint_lor_odd k]
    push_cast
    ring
  have ha0 : P12239053070984913945.a 0 = 1 := by
    simpa [P12239053070984913945.a] using hf0 0
  have ha1 : P12239053070984913945.a 1 = 2 := by
    simpa [P12239053070984913945.a] using hf1 0
  have ha2 : P12239053070984913945.a 2 = 3 := by
    simpa [P12239053070984913945.a] using hf2 0
  have ha3 : P12239053070984913945.a 3 = 4 := by
    simpa [P12239053070984913945.a] using hf3 0
  have ha4 : P12239053070984913945.a 4 = 7 := by
    simpa [P12239053070984913945.a] using hf0 1
  have hb0 : P11666463329436393676.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by decide)
    simpa [P11666463329436393676.a] using h
  have hb1 : P11666463329436393676.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by decide)
    simpa [P11666463329436393676.a] using h
  have hb2 : P11666463329436393676.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by decide)
    simpa [P11666463329436393676.a] using h
  have hb3 : P11666463329436393676.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by decide)
    simpa [P11666463329436393676.a] using h
  have hb4 : P11666463329436393676.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 3, 4, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by decide)
    simpa [P11666463329436393676.a] using h
  have main : ∀ n, P12239053070984913945.a n = P11666463329436393676.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]
      · push_neg at hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hrec : P11666463329436393676.a (m + 5) =
            P11666463329436393676.a (m + 4) + P11666463329436393676.a (m + 1) - P11666463329436393676.a m := by
          have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ m + 5 := by simp
          simp only [P11666463329436393676.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
            show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega,
            show m + 1 < m + 5 by omega, show m < m + 5 by omega, if_true]
        rw [hrec, ← IH (m + 4) (by omega), ← IH (m + 1) (by omega), ← IH m (by omega)]
        simp only [P12239053070984913945.a, SequenceMachineLib.memo_apply]
        obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
          ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
        interval_cases r
        · rw [show 4 * k + 0 + 5 = 4 * (k + 1) + 1 by ring, show 4 * k + 0 + 4 = 4 * (k + 1) by ring,
            show 4 * k + 0 + 1 = 4 * k + 1 by ring, show 4 * k + 0 = 4 * k by ring,
            hf1 (k + 1), hf0 (k + 1), hf1 k, hf0 k]
          push_cast
          ring
        · rw [show 4 * k + 1 + 5 = 4 * (k + 1) + 2 by ring, show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by ring,
            show 4 * k + 1 + 1 = 4 * k + 2 by ring, hf2 (k + 1), hf1 (k + 1), hf2 k, hf1 k]
          push_cast
          ring
        · rw [show 4 * k + 2 + 5 = 4 * (k + 1) + 3 by ring, show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by ring,
            show 4 * k + 2 + 1 = 4 * k + 3 by ring, hf3 (k + 1), hf2 (k + 1), hf3 k, hf2 k]
          push_cast
          ring
        · rw [show 4 * k + 3 + 5 = 4 * (k + 2) by ring, show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by ring,
            show 4 * k + 3 + 1 = 4 * (k + 1) by ring, hf0 (k + 2), hf3 (k + 1), hf0 (k + 1), hf3 k]
          push_cast
          ring
  intro n
  rw [main n]
  simp only [A047227, Nat.add_sub_cancel]

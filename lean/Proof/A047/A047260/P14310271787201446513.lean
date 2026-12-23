import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(3, n-2)/2+n)` -/
theorem A047260.P14310271787201446513.correct : A047260.P14310271787201446513.Spec := by
  intro n
  have hb0 : P13222535487743843889.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (show (0 : ℕ) < ([0, 1, 4, 5] : List ℕ).length by decide)]
    rfl
  have hb1 : P13222535487743843889.a 1 = 1 := by
    show SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 1 = 1
    rw [SequenceMachineLib.rec_of_lt _ _ (show (1 : ℕ) < ([0, 1, 4, 5] : List ℕ).length by decide)]
    rfl
  have hb2 : P13222535487743843889.a 2 = 4 := by
    show SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 2 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (show (2 : ℕ) < ([0, 1, 4, 5] : List ℕ).length by decide)]
    rfl
  have hb3 : P13222535487743843889.a 3 = 5 := by
    show SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 3 = 5
    rw [SequenceMachineLib.rec_of_lt _ _ (show (3 : ℕ) < ([0, 1, 4, 5] : List ℕ).length by decide)]
    rfl
  have hlen : ([0, 1, 4, 5] : List ℕ).length = 4 := rfl
  have hstep4 : ∀ x : ℕ, P13222535487743843889.a (x + 4) = P13222535487743843889.a x + 6 := by
    intro x
    show SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (x + 4) =
      SequenceMachineLib.rec ([0, 1, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) x + 6
    have hle : ([0, 1, 4, 5] : List ℕ).length ≤ x + 4 := by
      rw [hlen]
      omega
    rw [SequenceMachineLib.rec_of_le _ _ hle]
    simp [show x < x + 4 by omega]
  have hB : ∀ k : ℕ, P13222535487743843889.a (4 * k + 2) = 6 * k + 4 ∧
      P13222535487743843889.a (4 * k + 3) = 6 * k + 5 ∧
      P13222535487743843889.a (4 * k + 4) = 6 * k + 6 ∧
      P13222535487743843889.a (4 * k + 5) = 6 * k + 7 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hb2
      · simpa using hb3
      · have h := hstep4 0
        simpa [hb0] using h
      · have h := hstep4 1
        simpa [hb1] using h
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hstep4 (4 * k + 2)
        rw [show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by ring] at h
        rw [h, i1]
        ring
      · have h := hstep4 (4 * k + 3)
        rw [show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by ring] at h
        rw [h, i2]
        ring
      · have h := hstep4 (4 * k + 4)
        rw [show 4 * k + 4 + 4 = 4 * (k + 1) + 4 by ring] at h
        rw [h, i3]
        ring
      · have h := hstep4 (4 * k + 5)
        rw [show 4 * k + 5 + 4 = 4 * (k + 1) + 5 by ring] at h
        rw [h, i4]
        ring
  have keyLor : ∀ q s : ℕ, s < 4 → Nat.lor 3 (4 * q + s) = 4 * q + 3 := by
    intro q s hs
    apply Nat.eq_of_testBit_eq
    intro i
    change ((3 : ℕ) ||| (4 * q + s)).testBit i = (4 * q + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero, show (4 * q + 3) % 2 = 1 by omega]
    | succ i =>
      cases i with
      | zero =>
        simp only [Nat.testBit_succ]
        simp [Nat.testBit_zero, show (2 * q + 1) % 2 = 1 by omega,
          show (4 * q + 3) / 2 = 2 * q + 1 by omega]
      | succ j =>
        simp only [Nat.testBit_succ]
        simp [show ((4 * q + s) / 2 / 2) = q by omega,
          show ((4 * q + 3) / 2 / 2) = q by omega, Nat.testBit]
  have hcalc : ∀ k t : ℕ, t < 4 →
      P14310271787201446513.a (4 * k + 2 + t) = (((6 * k + 4 + t : ℕ)) : ℤ) := by
    intro k t ht
    have hdef : P14310271787201446513.a (4 * k + 2 + t) =
        ⌈((Int.lor 3 (((4 * k + 2 + t : ℕ) : ℤ) - 2) : ℚ) / 2 +
          ((4 * k + 2 + t : ℕ) : ℚ))⌉ := by
      simp only [P14310271787201446513.a, SequenceMachineLib.memo_apply]
    have hsub : (((4 * k + 2 + t : ℕ) : ℤ) - 2) = (((4 * k + t : ℕ)) : ℤ) := by
      push_cast
      ring
    have hlorz : Int.lor 3 (((4 * k + t : ℕ)) : ℤ) =
        (((Nat.lor 3 (4 * k + t)) : ℕ) : ℤ) := rfl
    rw [hdef, hsub, hlorz, keyLor k t ht, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hA : ∀ k : ℕ, P14310271787201446513.a (4 * k + 2) = (((6 * k + 4 : ℕ)) : ℤ) ∧
      P14310271787201446513.a (4 * k + 3) = (((6 * k + 5 : ℕ)) : ℤ) ∧
      P14310271787201446513.a (4 * k + 4) = (((6 * k + 6 : ℕ)) : ℤ) ∧
      P14310271787201446513.a (4 * k + 5) = (((6 * k + 7 : ℕ)) : ℤ) := by
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hcalc k 0 (by norm_num)
      rwa [show 4 * k + 2 + 0 = 4 * k + 2 by ring, show 6 * k + 4 + 0 = 6 * k + 4 by ring] at h
    · have h := hcalc k 1 (by norm_num)
      rwa [show 4 * k + 2 + 1 = 4 * k + 3 by ring, show 6 * k + 4 + 1 = 6 * k + 5 by ring] at h
    · have h := hcalc k 2 (by norm_num)
      rwa [show 4 * k + 2 + 2 = 4 * k + 4 by ring, show 6 * k + 4 + 2 = 6 * k + 6 by ring] at h
    · have h := hcalc k 3 (by norm_num)
      rwa [show 4 * k + 2 + 3 = 4 * k + 5 by ring, show 6 * k + 4 + 3 = 6 * k + 7 by ring] at h
  have ha0 : P14310271787201446513.a 0 = 0 := by
    simp only [P14310271787201446513.a, SequenceMachineLib.memo_apply]
    show ⌈((Int.lor 3 (-2 : ℤ) : ℚ) / 2 + (0 : ℚ))⌉ = (0 : ℤ)
    have hlor2 : Int.lor 3 (-2 : ℤ) = (-1 : ℤ) := by
      have e1 : (3 : ℤ) = Int.ofNat 3 := rfl
      have e2 : (-2 : ℤ) = Int.negSucc 1 := rfl
      rw [e1, e2]
      show Int.negSucc (Nat.ldiff 1 3) = Int.negSucc 0
      congr 1
      simp [Nat.ldiff, Nat.bitwise]
    rw [hlor2, Int.ceil_eq_iff]
    norm_num
  have ha1 : P14310271787201446513.a 1 = 1 := by
    simp only [P14310271787201446513.a, SequenceMachineLib.memo_apply]
    show ⌈((Int.lor 3 (-1 : ℤ) : ℚ) / 2 + (1 : ℚ))⌉ = (1 : ℤ)
    have hlor1 : Int.lor 3 (-1 : ℤ) = (-1 : ℤ) := by
      have e1 : (3 : ℤ) = Int.ofNat 3 := rfl
      have e2 : (-1 : ℤ) = Int.negSucc 0 := rfl
      rw [e1, e2]
      show Int.negSucc (Nat.ldiff 0 3) = Int.negSucc 0
      congr 1
      simp [Nat.ldiff, Nat.bitwise]
    rw [hlor1, Int.ceil_eq_iff]
    norm_num
  have hR : A047260 (n + 1) = ((P13222535487743843889.a n : ℕ) : ℤ) := by
    simp [A047260]
  rw [hR]
  by_cases hn2 : n < 2
  · interval_cases n
    · simp [ha0, hb0]
    · simp [ha1, hb1]
  · have hn : 2 ≤ n := by omega
    have hdecomp : ∃ k : ℕ, n = 4 * k + 2 ∨ n = 4 * k + 3 ∨ n = 4 * k + 4 ∨ n = 4 * k + 5 := by
      refine ⟨(n - 2) / 4, ?_⟩
      have hmod : (n - 2) % 4 = 0 ∨ (n - 2) % 4 = 1 ∨ (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3 := by omega
      have hdiv := Nat.div_add_mod (n - 2) 4
      rcases hmod with h | h | h | h
      · left
        omega
      · right
        left
        omega
      · right
        right
        left
        omega
      · right
        right
        right
        omega
    obtain ⟨k, hk | hk | hk | hk⟩ := hdecomp
    · subst hk
      obtain ⟨a1, -, -, -⟩ := hA k
      obtain ⟨b1, -, -, -⟩ := hB k
      rw [a1, b1]
    · subst hk
      obtain ⟨-, a2, -, -⟩ := hA k
      obtain ⟨-, b2, -, -⟩ := hB k
      rw [a2, b2]
    · subst hk
      obtain ⟨-, -, a3, -⟩ := hA k
      obtain ⟨-, -, b3, -⟩ := hB k
      rw [a3, b3]
    · subst hk
      obtain ⟨-, -, -, a4⟩ := hA k
      obtain ⟨-, -, -, b4⟩ := hB k
      rw [a4, b4]

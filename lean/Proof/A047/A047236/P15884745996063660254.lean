import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(2*n, char[3*n])` -/
theorem A047236.P15884745996063660254.correct : A047236.P15884745996063660254.Spec := by
  intro n
  have hf1 : ∀ j : ℕ, P15884745996063660254.f1 j = 3 * j := by
    intro j
    simp only [P15884745996063660254.f1, SequenceMachineLib.memo_apply]
  have hequiv : ∀ k : ℕ, (∃ j, P15884745996063660254.f1 j = k) ↔ k % 3 = 0 := by
    intro k
    constructor
    · rintro ⟨j, hj⟩
      rw [hf1 j] at hj
      omega
    · intro hmod
      refine ⟨k / 3, ?_⟩
      rw [hf1 (k / 3)]
      omega
  have key_xor : ∀ m : ℕ, Nat.xor (2 * m) 1 = 2 * m + 1 := by
    intro m
    first
      | apply Nat.eq_of_testBit_eq
      | apply Nat.ext_bitwise
    intro i
    cases i with
    | zero => simp
    | succ k =>
        have hdiv1 : (2 * m) / 2 = m := by omega
        have hdiv2 : (2 * m + 1) / 2 = m := by omega
        simp [Nat.testBit_succ, hdiv1, hdiv2]
  have ha_form : ∀ k : ℕ, (P15884745996063660254.a k : ℤ) =
      2 * (k : ℤ) + (if k % 3 = 0 then 1 else 0) := by
    intro k
    simp only [P15884745996063660254.a, SequenceMachineLib.memo_apply]
    by_cases hk : k % 3 = 0
    · have hex : ∃ j, P15884745996063660254.f1 j = k := (hequiv k).mpr hk
      have hx : Nat.xor (2 * k) 1 = 2 * k + 1 := key_xor k
      rw [if_pos hex, if_pos hk, hx]
      simp
    · have hnot : ¬ ∃ j, P15884745996063660254.f1 j = k :=
        fun h => hk ((hequiv k).mp h)
      rw [if_neg hnot, if_neg hk]
      simp
  have hb0 : P292911758985986532.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P292911758985986532.a] using h
  have hb1 : P292911758985986532.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P292911758985986532.a] using h
  have hb2 : P292911758985986532.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P292911758985986532.a] using h
  have hb3 : P292911758985986532.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P292911758985986532.a] using h
  have key : ∀ k : ℕ, (P15884745996063660254.a k : ℤ) =
      P292911758985986532.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k IH =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [ha_form 0, hb0]
          norm_num
        · rw [ha_form 1, hb1]
          norm_num
        · rw [ha_form 2, hb2]
          norm_num
        · rw [ha_form 3, hb3]
          norm_num
      · have hk4 : 4 ≤ k := by omega
        have hB : P292911758985986532.a k =
            P292911758985986532.a (k - 1) + P292911758985986532.a (k - 3) -
              P292911758985986532.a (k - 4) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) ([1, 2, 4, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simp; omega)
          have h1 : k - 1 < k := by omega
          have h3 : k - 3 < k := by omega
          have h4 : k - 4 < k := by omega
          simpa [P292911758985986532.a, h1, h3, h4] using h
        have IH1 := IH (k - 1) (by omega)
        have IH3 := IH (k - 3) (by omega)
        have IH4 := IH (k - 4) (by omega)
        have hc1 : (((k - 1) : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hc3 : (((k - 3) : ℕ) : ℤ) = (k : ℤ) - 3 := by omega
        have hc4 : (((k - 4) : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
        have hmod3 : (k - 3) % 3 = k % 3 := by omega
        have hmod14 : (k - 4) % 3 = (k - 1) % 3 := by omega
        rw [ha_form k, hB, ← IH1, ← IH3, ← IH4, ha_form (k - 1),
          ha_form (k - 3), ha_form (k - 4), hc1, hc3, hc4, hmod3, hmod14]
        by_cases hm : k % 3 = 0 <;> by_cases hm1 : (k - 1) % 3 = 0 <;>
          simp [hm, hm1] <;> ring
  simpa [A047236] using key n

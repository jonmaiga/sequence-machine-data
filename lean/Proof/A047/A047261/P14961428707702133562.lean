import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[ceil(2*n/3)+n²]` -/
theorem A047261.P14961428707702133562.correct : A047261.P14961428707702133562.Spec := by
  have hceil0 : ∀ k : ℕ, ⌈2 * (((3 * k : ℕ) : ℚ) / 3)⌉ = 2 * (k : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil1 : ∀ k : ℕ, ⌈2 * (((3 * k + 1 : ℕ) : ℚ) / 3)⌉ = 2 * (k : ℤ) + 1 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil2 : ∀ k : ℕ, ⌈2 * (((3 * k + 2 : ℕ) : ℚ) / 3)⌉ = 2 * (k : ℤ) + 2 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hleft : ∀ m : ℕ, P14961428707702133562.a m =
      if m % 3 = 2 then 2 * (m : ℤ) + 1 else 2 * (m : ℤ) + 2 := by
    intro m
    obtain ⟨k, hk | hk | hk⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := by
      refine ⟨m / 3, ?_⟩
      have h1 := Nat.div_add_mod m 3
      have h2 := Nat.mod_lt m (show 0 < 3 by norm_num)
      omega
    · rw [hk]
      simp only [P14961428707702133562.a, P14961428707702133562.f1, SequenceMachineLib.memo_apply]
      rw [hceil0 k, hceil1 k, if_neg (show ¬ (3 * k) % 3 = 2 by omega)]
      push_cast
      ring
    · rw [hk]
      simp only [P14961428707702133562.a, P14961428707702133562.f1, SequenceMachineLib.memo_apply]
      rw [hceil1 k, hceil2 k, if_neg (show ¬ (3 * k + 1) % 3 = 2 by omega)]
      push_cast
      ring
    · rw [hk]
      have e : 3 * k + 2 + 1 = 3 * (k + 1) := by ring
      simp only [P14961428707702133562.a, P14961428707702133562.f1, SequenceMachineLib.memo_apply, e]
      rw [hceil2 k, hceil0 (k + 1), if_pos (show (3 * k + 2) % 3 = 2 by omega)]
      push_cast
      ring
  have hs0 : P2974273248751901373.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hs1 : P2974273248751901373.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hs2 : P2974273248751901373.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hs3 : P2974273248751901373.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 4, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([2, 4, 5, 8] : List ℤ).length by decide)
    simpa [P2974273248751901373.a] using h
  have hrec : ∀ m : ℕ, P2974273248751901373.a m =
      if m % 3 = 2 then 2 * (m : ℤ) + 1 else 2 * (m : ℤ) + 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hs0, hs1, hs2, hs3]
      · have hm4 : 4 ≤ m := by omega
        have hstep : P2974273248751901373.a m =
            P2974273248751901373.a (m - 1) + P2974273248751901373.a (m - 3) -
              P2974273248751901373.a (m - 4) := by
          have hle : ([2, 4, 5, 8] : List ℤ).length ≤ m := by
            have hlen : ([2, 4, 5, 8] : List ℤ).length = 4 := rfl
            omega
          have h := SequenceMachineLib.rec_of_le ([2, 4, 5, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
          simp only [P2974273248751901373.a]
          rw [h]
          simp only [if_pos (show m - 1 < m by omega), if_pos (show m - 3 < m by omega),
            if_pos (show m - 4 < m by omega)]
        rw [hstep, ih (m - 1) (by omega), ih (m - 3) (by omega), ih (m - 4) (by omega)]
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
          have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
          omega
        have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have c3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
        have c4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
        rcases hmod with hm0 | hm1 | hm2
        · rw [if_pos (show (m - 1) % 3 = 2 by omega),
            if_neg (show ¬ (m - 3) % 3 = 2 by omega),
            if_pos (show (m - 4) % 3 = 2 by omega),
            if_neg (show ¬ m % 3 = 2 by omega), c1, c3, c4]
          ring
        · rw [if_neg (show ¬ (m - 1) % 3 = 2 by omega),
            if_neg (show ¬ (m - 3) % 3 = 2 by omega),
            if_neg (show ¬ (m - 4) % 3 = 2 by omega),
            if_neg (show ¬ m % 3 = 2 by omega), c1, c3, c4]
          ring
        · rw [if_neg (show ¬ (m - 1) % 3 = 2 by omega),
            if_pos (show (m - 3) % 3 = 2 by omega),
            if_neg (show ¬ (m - 4) % 3 = 2 by omega),
            if_pos (show m % 3 = 2 by omega), c1, c3, c4]
          ring
  intro n
  have hA : A047261 (n + 1) = P2974273248751901373.a n := by
    simp only [A047261, Nat.add_sub_cancel]
  rw [hleft n, hA, hrec n]

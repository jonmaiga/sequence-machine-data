import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `runs[or(n, n+1)]+2*n` -/
theorem A047259.P10318503339808707963.correct : A047259.P10318503339808707963.Spec := by
  intro n
  have hlor_self : ∀ x : ℕ, Nat.lor x x = x := by
    intro x
    change (x ||| x) = x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor]
    simp
  have hlor2 : ∀ x y a b : ℕ, a < 2 → b < 2 →
      Nat.lor (2 * x + a) (2 * y + b) = 2 * Nat.lor x y + Nat.lor a b := by
    intro x y a b ha hb
    change ((2 * x + a) ||| (2 * y + b)) = 2 * (x ||| y) + (a ||| b)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        simp only [Nat.testBit_zero]
        have ea : (2 * x + a) % 2 = a := by omega
        have eb : (2 * y + b) % 2 = b := by omega
        have ec : (2 * (x ||| y) + (a ||| b)) % 2 = (a ||| b) % 2 := by omega
        rw [ea, eb, ec]
        interval_cases a <;> interval_cases b <;> decide
    | succ i =>
        simp only [Nat.testBit_succ]
        have hab_lt : (a ||| b) < 2 := by
          interval_cases a <;> interval_cases b <;> decide
        have ea : (2 * x + a) / 2 = x := by omega
        have eb : (2 * y + b) / 2 = y := by omega
        have ec : (2 * (x ||| y) + (a ||| b)) / 2 = x ||| y := by omega
        rw [ea, eb, ec, Nat.testBit_lor]
  have hge_right : ∀ a b : ℕ, b ≤ Nat.lor a b := by
    have aux : ∀ N a b : ℕ, a + b = N → b ≤ Nat.lor a b := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N IH =>
          intro a b hab
          obtain ⟨a1, a0, ha, ha0⟩ : ∃ a1 a0 : ℕ, a = 2 * a1 + a0 ∧ a0 < 2 :=
            ⟨a / 2, a % 2, by omega, by omega⟩
          obtain ⟨b1, b0, hb, hb0⟩ : ∃ b1 b0 : ℕ, b = 2 * b1 + b0 ∧ b0 < 2 :=
            ⟨b / 2, b % 2, by omega, by omega⟩
          subst ha
          subst hb
          by_cases hS : a1 + b1 = 0
          · have ha1 : a1 = 0 := by omega
            have hb1 : b1 = 0 := by omega
            subst ha1
            subst hb1
            interval_cases a0 <;> interval_cases b0 <;> decide
          · have hlt : a1 + b1 < N := by omega
            have ih := IH (a1 + b1) hlt a1 b1 rfl
            have hlow : b0 ≤ Nat.lor a0 b0 := by
              interval_cases a0 <;> interval_cases b0 <;> decide
            have hdecomp := hlor2 a1 b1 a0 b0 ha0 hb0
            omega
    intro a b
    exact aux (a + b) a b rfl
  have hlor4 : ∀ x y a b : ℕ, a < 4 → b < 4 →
      Nat.lor (4 * x + a) (4 * y + b) = 4 * Nat.lor x y + Nat.lor a b := by
    intro x y a b ha hb
    have ea : 4 * x + a = 2 * (2 * x + a / 2) + a % 2 := by omega
    have eb : 4 * y + b = 2 * (2 * y + b / 2) + b % 2 := by omega
    have hlow : Nat.lor a b = 2 * Nat.lor (a / 2) (b / 2) + Nat.lor (a % 2) (b % 2) := by
      have h := hlor2 (a / 2) (b / 2) (a % 2) (b % 2) (by omega) (by omega)
      rwa [show 2 * (a / 2) + a % 2 = a by omega, show 2 * (b / 2) + b % 2 = b by omega] at h
    rw [ea, eb]
    rw [hlor2 (2 * x + a / 2) (2 * y + b / 2) (a % 2) (b % 2) (by omega) (by omega),
      hlor2 x y (a / 2) (b / 2) (by omega) (by omega), hlow]
    ring
  have hf_eq : ∀ j : ℕ, P10318503339808707963.f1 j = Nat.lor j (j + 1) := by
    intro j
    simp only [P10318503339808707963.f1, SequenceMachineLib.memo_apply]
  have hF0 : ∀ q : ℕ, P10318503339808707963.f1 (4 * q) = 4 * q + 1 := by
    intro q
    have h := hlor4 q q 0 1 (by omega) (by omega)
    simp only [Nat.add_zero, hlor_self] at h
    have h01 : Nat.lor 0 1 = 1 := rfl
    rw [h01] at h
    rw [hf_eq]
    exact h
  have hF1 : ∀ q : ℕ, P10318503339808707963.f1 (4 * q + 1) = 4 * q + 3 := by
    intro q
    have h := hlor4 q q 1 2 (by omega) (by omega)
    simp only [hlor_self] at h
    have h12 : Nat.lor 1 2 = 3 := rfl
    rw [h12] at h
    rw [hf_eq, show 4 * q + 1 + 1 = 4 * q + 2 by ring]
    exact h
  have hF2 : ∀ q : ℕ, P10318503339808707963.f1 (4 * q + 2) = 4 * q + 3 := by
    intro q
    have h := hlor4 q q 2 3 (by omega) (by omega)
    simp only [hlor_self] at h
    have h23 : Nat.lor 2 3 = 3 := rfl
    rw [h23] at h
    rw [hf_eq, show 4 * q + 2 + 1 = 4 * q + 3 by ring]
    exact h
  have hF3 : ∀ q : ℕ, 4 * q + 7 ≤ P10318503339808707963.f1 (4 * q + 3) := by
    intro q
    have h := hlor4 q (q + 1) 3 0 (by omega) (by omega)
    have h30 : Nat.lor 3 0 = 3 := rfl
    simp only [Nat.add_zero, h30] at h
    have hge := hge_right q (q + 1)
    rw [hf_eq, show 4 * q + 3 + 1 = 4 * (q + 1) by ring]
    omega
  have hchange : ∀ j : ℕ, (j = 0 ∨ P10318503339808707963.f1 j ≠ P10318503339808707963.f1 (j - 1)) ↔ j % 4 ≠ 2 := by
    intro j
    obtain ⟨q, r, hrlt, hj⟩ : ∃ q r : ℕ, r < 4 ∧ j = 4 * q + r :=
      ⟨j / 4, j % 4, by omega, by omega⟩
    subst hj
    interval_cases r
    · simp only [Nat.add_zero]
      by_cases hq : q = 0
      · subst hq
        simp
      · have h1 := hF0 q
        have h3 := hF3 (q - 1)
        have e : 4 * q - 1 = 4 * (q - 1) + 3 := by omega
        rw [e, h1]
        constructor <;> intro h <;> omega
    · have e : 4 * q + 1 - 1 = 4 * q := by omega
      rw [e, hF1 q, hF0 q]
      constructor <;> intro h <;> omega
    · have e : 4 * q + 2 - 1 = 4 * q + 1 := by omega
      rw [e, hF2 q, hF1 q]
      constructor <;> intro h <;> omega
    · have h3 := hF3 q
      have e : 4 * q + 3 - 1 = 4 * q + 2 := by omega
      rw [e, hF2 q]
      constructor <;> intro h <;> omega
  have hfun : (fun j => j = 0 ∨ P10318503339808707963.f1 j ≠ P10318503339808707963.f1 (j - 1)) =
      (fun j => j % 4 ≠ 2) := by
    funext j
    exact propext (hchange j)
  have hnth_pred : ∀ k : ℕ, Nat.nth (fun j => j = 0 ∨ P10318503339808707963.f1 j ≠ P10318503339808707963.f1 (j - 1)) k =
      Nat.nth (fun j => j % 4 ≠ 2) k := by
    intro k
    rw [hfun]
  have hcs_true : ∀ m : ℕ, m % 4 ≠ 2 →
      Nat.count (fun j => j % 4 ≠ 2) (m + 1) = Nat.count (fun j => j % 4 ≠ 2) m + 1 := by
    intro m hm
    rw [Nat.count_succ, if_pos hm]
  have hcs_false : ∀ m : ℕ, ¬ m % 4 ≠ 2 →
      Nat.count (fun j => j % 4 ≠ 2) (m + 1) = Nat.count (fun j => j % 4 ≠ 2) m := by
    intro m hm
    rw [Nat.count_succ, if_neg hm, add_zero]
  have hcount_block : ∀ q : ℕ, Nat.count (fun j => j % 4 ≠ 2) (4 * q) = 3 * q ∧
      Nat.count (fun j => j % 4 ≠ 2) (4 * q + 1) = 3 * q + 1 ∧
      Nat.count (fun j => j % 4 ≠ 2) (4 * q + 3) = 3 * q + 2 := by
    intro q
    induction q with
    | zero =>
        have b0 := hcs_true 0 (by omega)
        have b1 := hcs_true (0 + 1) (by omega)
        have b2 := hcs_false (0 + 1 + 1) (by omega)
        have hz : Nat.count (fun j => j % 4 ≠ 2) 0 = 0 := by simp
        refine ⟨?_, ?_, ?_⟩
        · rw [show 4 * 0 = 0 by ring]
          omega
        · rw [show 4 * 0 + 1 = 0 + 1 by ring]
          omega
        · rw [show 4 * 0 + 3 = 0 + 1 + 1 + 1 by ring]
          omega
    | succ q IH =>
        obtain ⟨ih0, ih1, ih3⟩ := IH
        have ht0 := hcs_true (4 * q) (by omega)
        have ht1 := hcs_true (4 * q + 1) (by omega)
        have ht2 := hcs_false (4 * q + 1 + 1) (by omega)
        have ht3 := hcs_true (4 * q + 1 + 1 + 1) (by omega)
        have ht4 := hcs_true (4 * q + 1 + 1 + 1 + 1) (by omega)
        have ht5 := hcs_true (4 * q + 1 + 1 + 1 + 1 + 1) (by omega)
        have ht6 := hcs_false (4 * q + 1 + 1 + 1 + 1 + 1 + 1) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by ring]
          omega
        · rw [show 4 * (q + 1) + 1 = 4 * q + 1 + 1 + 1 + 1 + 1 by ring]
          omega
        · rw [show 4 * (q + 1) + 3 = 4 * q + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
          omega
  have hnth_formula : ∀ k : ℕ, Nat.nth (fun j => j % 4 ≠ 2) k = k + (k + 1) / 3 := by
    intro k
    obtain ⟨q, s, hs, hk⟩ : ∃ q s : ℕ, s < 3 ∧ k = 3 * q + s :=
      ⟨k / 3, k % 3, by omega, by omega⟩
    subst hk
    have hblock := hcount_block q
    interval_cases s
    · simp only [Nat.add_zero]
      have hpt : (fun j => j % 4 ≠ 2) (4 * q) := by
        show (4 * q) % 4 ≠ 2
        omega
      have hnth : Nat.nth (fun j => j % 4 ≠ 2) (Nat.count (fun j => j % 4 ≠ 2) (4 * q)) = 4 * q :=
        Nat.nth_count hpt
      rw [hblock.1] at hnth
      rw [show 3 * q + (3 * q + 1) / 3 = 4 * q by omega]
      exact hnth
    · have hpt : (fun j => j % 4 ≠ 2) (4 * q + 1) := by
        show (4 * q + 1) % 4 ≠ 2
        omega
      have hnth : Nat.nth (fun j => j % 4 ≠ 2) (Nat.count (fun j => j % 4 ≠ 2) (4 * q + 1)) = 4 * q + 1 :=
        Nat.nth_count hpt
      rw [hblock.2.1] at hnth
      rw [show 3 * q + 1 + (3 * q + 1 + 1) / 3 = 4 * q + 1 by omega]
      exact hnth
    · have hpt : (fun j => j % 4 ≠ 2) (4 * q + 3) := by
        show (4 * q + 3) % 4 ≠ 2
        omega
      have hnth : Nat.nth (fun j => j % 4 ≠ 2) (Nat.count (fun j => j % 4 ≠ 2) (4 * q + 3)) = 4 * q + 3 :=
        Nat.nth_count hpt
      rw [hblock.2.2] at hnth
      rw [show 3 * q + 2 + (3 * q + 2 + 1) / 3 = 4 * q + 3 by omega]
      exact hnth
  have hb0 : P9768234234403488961.a 0 = 1 := by
    simp only [P9768234234403488961.a]
    exact SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (by simp)
  have hb1 : P9768234234403488961.a 1 = 4 := by
    simp only [P9768234234403488961.a]
    exact SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (by simp)
  have hb2 : P9768234234403488961.a 2 = 5 := by
    simp only [P9768234234403488961.a]
    exact SequenceMachineLib.rec_of_lt ([1, 4, 5] : List ℕ) (fun n a => a (n - 3) + 6) (by simp)
  have hb_rec : ∀ m : ℕ, 3 ≤ m → P9768234234403488961.a m = P9768234234403488961.a (m - 3) + 6 := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5] : List ℕ) (fun t a => a (t - 3) + 6) (n := m) (by simpa using hm)
    simp only [P9768234234403488961.a]
    rw [h]
    dsimp only
    rw [if_pos (by omega)]
  have hb_formula : ∀ m : ℕ, P9768234234403488961.a m = if m % 3 = 1 then 2 * m + 2 else 2 * m + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m IH =>
        by_cases hm : m < 3
        · interval_cases m <;> simp [hb0, hb1, hb2]
        · rw [hb_rec m (by omega), IH (m - 3) (by omega)]
          have hmod : (m - 3) % 3 = m % 3 := by omega
          rw [hmod]
          split_ifs <;> omega
  have hleft : ∀ m : ℕ, P10318503339808707963.a m = if m % 3 = 1 then 2 * m + 2 else 2 * m + 1 := by
    intro m
    simp only [P10318503339808707963.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth_pred, hnth_formula]
    split_ifs with hm <;> omega
  have hNat : P10318503339808707963.a n = P9768234234403488961.a n := by
    rw [hleft n, hb_formula n]
  simp only [A047259, Nat.add_sub_cancel]
  exact_mod_cast hNat

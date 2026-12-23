import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n²+3+n, 5)]` -/
theorem A047212.P526352123272920601.correct : A047212.P526352123272920601.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation (j ^ 2 + 3 + j) 5 = 0 ↔ ¬ 5 ∣ (j ^ 2 + 3 + j) := by
    intro j
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, by omega, hdvd⟩
      · intro _
        rfl
  have hdvd_iff : ∀ j : ℕ, (5 ∣ (j ^ 2 + 3 + j)) ↔ (j % 5 = 1 ∨ j % 5 = 3) := by
    intro j
    have hmodeq : (j ^ 2 + 3 + j) % 5 = ((j % 5) ^ 2 + 3 + (j % 5)) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    have hlt : j % 5 < 5 := Nat.mod_lt j (by norm_num)
    have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, hmodeq]
    rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
  have hp_iff : ∀ j : ℕ, P526352123272920601.f1 j = P526352123272920601.f2 j ↔
      j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 4 := by
    intro j
    simp only [P526352123272920601.f1, P526352123272920601.f2, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hndvd : ¬ 5 ∣ (j ^ 2 + 3 + j) := (hv j).mp h.symm
      rw [hdvd_iff j] at hndvd
      omega
    · intro h
      have hndvd : ¬ 5 ∣ (j ^ 2 + 3 + j) := by
        rw [hdvd_iff j]
        omega
      rw [(hv j).mpr hndvd]
  have hp_b : ∀ n : ℕ, (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
      (n + (2 * n + 2) / 3) := by
    intro n
    show P526352123272920601.f1 (n + (2 * n + 2) / 3) =
      P526352123272920601.f2 (n + (2 * n + 2) / 3)
    rw [hp_iff]
    omega
  have hcount : ∀ n : ℕ, Nat.count
      (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
      (n + (2 * n + 2) / 3) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have e1 := Nat.div_add_mod (2 * n + 2) 3
      have e2 := Nat.div_add_mod (2 * (n + 1) + 2) 3
      rcases hcases with hc | hc | hc
      · have m1 : (2 * n + 2) % 3 = 2 := by omega
        have m2 : (2 * (n + 1) + 2) % 3 = 1 := by omega
        have hb : (n + 1) + (2 * (n + 1) + 2) / 3 = ((n + (2 * n + 2) / 3) + 1) + 1 := by omega
        have hmid : ¬ (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
            ((n + (2 * n + 2) / 3) + 1) := by
          show ¬ P526352123272920601.f1 ((n + (2 * n + 2) / 3) + 1) =
            P526352123272920601.f2 ((n + (2 * n + 2) / 3) + 1)
          rw [hp_iff]
          omega
        rw [hb, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have m1 : (2 * n + 2) % 3 = 1 := by omega
        have m2 : (2 * (n + 1) + 2) % 3 = 0 := by omega
        have hb : (n + 1) + (2 * (n + 1) + 2) / 3 = ((n + (2 * n + 2) / 3) + 1) + 1 := by omega
        have hmid : ¬ (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
            ((n + (2 * n + 2) / 3) + 1) := by
          show ¬ P526352123272920601.f1 ((n + (2 * n + 2) / 3) + 1) =
            P526352123272920601.f2 ((n + (2 * n + 2) / 3) + 1)
          rw [hp_iff]
          omega
        rw [hb, Nat.count_succ, Nat.count_succ, ih]
        simp [hmid, hp_b n]
      · have m1 : (2 * n + 2) % 3 = 0 := by omega
        have m2 : (2 * (n + 1) + 2) % 3 = 2 := by omega
        have hb : (n + 1) + (2 * (n + 1) + 2) / 3 = (n + (2 * n + 2) / 3) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth
      (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j) n =
      n + (2 * n + 2) / 3 := by
    intro n
    have hnc : Nat.nth
        (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
        (Nat.count (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j)
          (n + (2 * n + 2) / 3)) = n + (2 * n + 2) / 3 :=
      Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hrec : ∀ k : ℕ, 4 ≤ k → A047212.P2417433116165128359.a k =
      A047212.P2417433116165128359.a (k - 1) +
      A047212.P2417433116165128359.a (k - 3) -
      A047212.P2417433116165128359.a (k - 4) := by
    intro k hk
    have hlen : ([0, 2, 4, 5] : List ℤ).length ≤ k := by
      have hlen4 : ([0, 2, 4, 5] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [A047212.P2417433116165128359.a]
    rw [h]
    dsimp only
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
      if_pos (show k - 4 < k by omega)]
  have hSeq : ∀ n : ℕ, ((n + (2 * n + 2) / 3 : ℕ) : ℤ) =
      A047212.P2417433116165128359.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [A047212.P2417433116165128359.a,
          SequenceMachineLib.rec_of_lt]
      · have hn4 : 4 ≤ n := by omega
        rw [hrec n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega),
          ← ih (n - 4) (by omega)]
        have hnat : (n + (2 * n + 2) / 3) + ((n - 4) + (2 * (n - 4) + 2) / 3) =
            ((n - 1) + (2 * (n - 1) + 2) / 3) + ((n - 3) + (2 * (n - 3) + 2) / 3) := by
          have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
          have e0 := Nat.div_add_mod (2 * n + 2) 3
          have e1 := Nat.div_add_mod (2 * (n - 1) + 2) 3
          have e3 := Nat.div_add_mod (2 * (n - 3) + 2) 3
          have e4 := Nat.div_add_mod (2 * (n - 4) + 2) 3
          rcases hcases with hc | hc | hc
          · have m0 : (2 * n + 2) % 3 = 2 := by omega
            have m1 : (2 * (n - 1) + 2) % 3 = 0 := by omega
            have m3 : (2 * (n - 3) + 2) % 3 = 2 := by omega
            have m4 : (2 * (n - 4) + 2) % 3 = 0 := by omega
            omega
          · have m0 : (2 * n + 2) % 3 = 1 := by omega
            have m1 : (2 * (n - 1) + 2) % 3 = 2 := by omega
            have m3 : (2 * (n - 3) + 2) % 3 = 1 := by omega
            have m4 : (2 * (n - 4) + 2) % 3 = 2 := by omega
            omega
          · have m0 : (2 * n + 2) % 3 = 0 := by omega
            have m1 : (2 * (n - 1) + 2) % 3 = 1 := by omega
            have m3 : (2 * (n - 3) + 2) % 3 = 0 := by omega
            have m4 : (2 * (n - 4) + 2) % 3 = 1 := by omega
            omega
        have hcast : ((n + (2 * n + 2) / 3 : ℕ) : ℤ) +
            (((n - 4) + (2 * (n - 4) + 2) / 3 : ℕ) : ℤ) =
            (((n - 1) + (2 * (n - 1) + 2) / 3 : ℕ) : ℤ) +
            (((n - 3) + (2 * (n - 3) + 2) / 3 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        linarith
  intro n
  have ha : P526352123272920601.a n = SequenceMachineLib.nth
      (fun j => P526352123272920601.f1 j = P526352123272920601.f2 j) n := by
    simp [P526352123272920601.a]
  rw [ha, hnth n]
  have hRhs : A047212 (n + 1) = A047212.P2417433116165128359.a n := by
    simp [A047212]
  rw [hRhs]
  exact hSeq n

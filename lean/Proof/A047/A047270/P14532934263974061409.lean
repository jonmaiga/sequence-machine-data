import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[xor(2, n), n]+n+1` -/
theorem A047270.P14532934263974061409.correct : A047270.P14532934263974061409.Spec := by
  intro n
  simp only [P14532934263974061409.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  set p : ℕ → Prop := fun j => P14532934263974061409.f1 j < P14532934263974061409.f2 j with hp_def
  set g : ℕ → ℕ := fun n => 2 * n + (2 - n % 2) with hg_def
  have hp_iff : ∀ m, p m ↔ m % 4 = 2 ∨ m % 4 = 3 := by
    intro m
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r :=
      ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm4 : (4 * q + r) % 4 = r := by omega
    have hxdiv : (Nat.xor 2 (4 * q + r)) / 4 = q := by
      have h : (Nat.xor 2 (4 * q + r)) / 2 ^ 2 = 2 / 2 ^ 2 ^^^ (4 * q + r) / 2 ^ 2 :=
        Nat.xor_div_two_pow
      have hd : (4 * q + r) / 4 = q := by omega
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hd] at h
      simpa using h
    have hxmod : (Nat.xor 2 (4 * q + r)) % 4 = 2 ^^^ r := by
      have h : (Nat.xor 2 (4 * q + r)) % 2 ^ 2 = 2 % 2 ^ 2 ^^^ (4 * q + r) % 2 ^ 2 :=
        Nat.xor_mod_two_pow
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, hm4] at h
      simpa using h
    have hx : Nat.xor 2 (4 * q + r) = 4 * q + (2 ^^^ r) := by
      calc Nat.xor 2 (4 * q + r)
          = 4 * ((Nat.xor 2 (4 * q + r)) / 4) + ((Nat.xor 2 (4 * q + r)) % 4) := by
            rw [Nat.div_add_mod]
        _ = 4 * q + (2 ^^^ r) := by
            rw [hxdiv, hxmod]
    simp only [hp_def, P14532934263974061409.f1, P14532934263974061409.f2,
      SequenceMachineLib.memo_apply]
    rw [hx, hm4]
    interval_cases r <;> norm_num <;> omega
  have hpg : ∀ n, p (g n) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm2 : (2 * q + r) % 2 = r := by omega
    rw [hp_iff]
    simp only [hg_def, hm2]
    interval_cases r <;> omega
  have hstep : ∀ n, g (n + 1) = g n + 1 ∨
      (g (n + 1) = g n + 3 ∧ ¬ p (g n + 1) ∧ ¬ p (g n + 2)) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm2 : (2 * q + r) % 2 = r := by omega
    have hm21 : (2 * q + r + 1) % 2 = (r + 1) % 2 := by omega
    simp only [hg_def, hm2, hm21, hp_iff]
    interval_cases r <;> omega
  have hcount : ∀ n, Nat.count p (g n) = n := by
    intro n
    induction n with
    | zero =>
      have hg0 : g 0 = 2 := by simp [hg_def]
      rw [hg0, show (2 : ℕ) = 1 + 1 by norm_num, Nat.count_succ, Nat.count_succ]
      simp [hp_iff]
    | succ n ih =>
      rcases hstep n with hs | ⟨hs, hnot1, hnot2⟩
      · rw [hs, Nat.count_succ]
        simp [ih, hpg n]
      · have hnot2' : ¬ p ((g n + 1) + 1) := by
          rw [show (g n + 1) + 1 = g n + 2 by omega]
          exact hnot2
        have e3 : g n + 3 = (g n + 2) + 1 := by omega
        have e2 : g n + 2 = (g n + 1) + 1 := by omega
        rw [hs, e3, Nat.count_succ, e2, Nat.count_succ, Nat.count_succ]
        simp [ih, hpg n, hnot1, hnot2']
  have hnth : ∀ n, Nat.nth p n = g n := by
    intro n
    have h : Nat.nth p (Nat.count p (g n)) = g n := Nat.nth_count (hpg n)
    rw [hcount n] at h
    exact h
  have hg2 : ∀ n, g (n + 2) = g n + 4 := by
    intro n
    have hm : (n + 2) % 2 = n % 2 := by omega
    simp only [hg_def, hm]
    omega
  have hB : ∀ k, A047270.P15727693448876190263.a k = g k + (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;> norm_num [A047270.P15727693448876190263.a, hg_def,
          SequenceMachineLib.rec_of_lt]
      · have hk2 : 2 ≤ k := by omega
        have hle : ([3, 5] : List ℕ).length ≤ k := by
          simp
          omega
        have hrec : A047270.P15727693448876190263.a k =
            A047270.P15727693448876190263.a (k - 2) + 6 := by
          simp only [A047270.P15727693448876190263.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show k - 2 < k by omega]
        rw [hrec, ih (k - 2) (by omega)]
        have e : g k = g (k - 2) + 4 := by
          have h := hg2 (k - 2)
          rwa [show k - 2 + 2 = k by omega] at h
        rw [e]
        omega
  simp only [A047270, Nat.add_sub_cancel]
  rw [hnth n, hB n]

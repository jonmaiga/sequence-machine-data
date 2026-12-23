import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, xor(6, n)-2]` -/
theorem A047393.P8988577829622757774.correct : A047393.P8988577829622757774.Spec := by
  intro n
  simp only [P8988577829622757774.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  set p : ℕ → Prop := fun j => (P8988577829622757774.f1 j : ℤ) < P8988577829622757774.f2 j with hp_def
  set g : ℕ → ℕ := fun n => 8 * (n / 2) + n % 2 with hg_def
  have hp_iff : ∀ m, p m ↔ m % 8 = 0 ∨ m % 8 = 1 := by
    intro m
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ m = 8 * q + r :=
      ⟨m / 8, m % 8, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm8 : (8 * q + r) % 8 = r := by omega
    have hxdiv : (Nat.xor 6 (8 * q + r)) / 8 = q := by
      have h : (Nat.xor 6 (8 * q + r)) / 2 ^ 3 = 6 / 2 ^ 3 ^^^ (8 * q + r) / 2 ^ 3 :=
        Nat.xor_div_two_pow
      have hd : (8 * q + r) / 8 = q := by omega
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num, hd] at h
      simpa using h
    have hxmod : (Nat.xor 6 (8 * q + r)) % 8 = 6 ^^^ r := by
      have h : (Nat.xor 6 (8 * q + r)) % 2 ^ 3 = 6 % 2 ^ 3 ^^^ (8 * q + r) % 2 ^ 3 :=
        Nat.xor_mod_two_pow
      rw [show (2 : ℕ) ^ 3 = 8 by norm_num, hm8] at h
      simpa using h
    have hx : Nat.xor 6 (8 * q + r) = 8 * q + (6 ^^^ r) := by
      calc Nat.xor 6 (8 * q + r)
          = 8 * ((Nat.xor 6 (8 * q + r)) / 8) + ((Nat.xor 6 (8 * q + r)) % 8) := by
            rw [Nat.div_add_mod]
        _ = 8 * q + (6 ^^^ r) := by
            rw [hxdiv, hxmod]
    simp only [hp_def, P8988577829622757774.f1, P8988577829622757774.f2,
      SequenceMachineLib.memo_apply]
    rw [hx, hm8]
    interval_cases r <;> norm_num <;> omega
  have hpg : ∀ n, p (g n) := by
    intro n
    rw [hp_iff]
    have hmod : g n % 8 = n % 2 := by
      simp only [hg_def]
      omega
    rw [hmod]
    omega
  have hstep : ∀ n, g (n + 1) = g n + 1 ∨
      (g (n + 1) = g n + 7 ∧ ¬ p (g n + 1) ∧ ¬ p (g n + 2) ∧ ¬ p (g n + 3) ∧
        ¬ p (g n + 4) ∧ ¬ p (g n + 5) ∧ ¬ p (g n + 6)) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hm2 : (2 * q + r) % 2 = r := by omega
    have hd2 : (2 * q + r) / 2 = q := by omega
    have hm21 : (2 * q + r + 1) % 2 = (r + 1) % 2 := by omega
    have hd21 : (2 * q + r + 1) / 2 = q + r := by omega
    simp only [hg_def, hm2, hd2, hm21, hd21, hp_iff]
    interval_cases r <;> omega
  have hcount : ∀ n, Nat.count p (g n) = n := by
    intro n
    induction n with
    | zero =>
      have hg0 : g 0 = 0 := by simp [hg_def]
      rw [hg0]
      simp
    | succ n ih =>
      rcases hstep n with hs | ⟨hs, hn1, hn2, hn3, hn4, hn5, hn6⟩
      · rw [hs, Nat.count_succ]
        simp [ih, hpg n]
      · have hn2' : ¬ p ((g n + 1) + 1) := by
          rw [show (g n + 1) + 1 = g n + 2 by omega]
          exact hn2
        have hn3' : ¬ p ((g n + 2) + 1) := by
          rw [show (g n + 2) + 1 = g n + 3 by omega]
          exact hn3
        have hn4' : ¬ p ((g n + 3) + 1) := by
          rw [show (g n + 3) + 1 = g n + 4 by omega]
          exact hn4
        have hn5' : ¬ p ((g n + 4) + 1) := by
          rw [show (g n + 4) + 1 = g n + 5 by omega]
          exact hn5
        have hn6' : ¬ p ((g n + 5) + 1) := by
          rw [show (g n + 5) + 1 = g n + 6 by omega]
          exact hn6
        have e7 : g n + 7 = (g n + 6) + 1 := by omega
        have e6 : g n + 6 = (g n + 5) + 1 := by omega
        have e5 : g n + 5 = (g n + 4) + 1 := by omega
        have e4 : g n + 4 = (g n + 3) + 1 := by omega
        have e3 : g n + 3 = (g n + 2) + 1 := by omega
        have e2 : g n + 2 = (g n + 1) + 1 := by omega
        rw [hs, e7, Nat.count_succ, e6, Nat.count_succ, e5, Nat.count_succ,
          e4, Nat.count_succ, e3, Nat.count_succ, e2, Nat.count_succ, Nat.count_succ]
        simp [ih, hpg n, hn1, hn2', hn3', hn4', hn5', hn6']
  have hnth : ∀ n, Nat.nth p n = g n := by
    intro n
    have h : Nat.nth p (Nat.count p (g n)) = g n := Nat.nth_count (hpg n)
    rw [hcount n] at h
    exact h
  have hg2 : ∀ n, g (n + 2) = g n + 8 := by
    intro n
    have hd : (n + 2) / 2 = n / 2 + 1 := by omega
    have hm : (n + 2) % 2 = n % 2 := by omega
    simp only [hg_def, hd, hm]
    omega
  have hB : ∀ k, A047393.P14045623607863787034.a k = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;> norm_num [A047393.P14045623607863787034.a, hg_def,
          SequenceMachineLib.rec_of_lt]
      · have hk2 : 2 ≤ k := by omega
        have hle : ([0, 1] : List ℕ).length ≤ k := by
          simp
          omega
        have hrec : A047393.P14045623607863787034.a k =
            A047393.P14045623607863787034.a (k - 2) + 8 := by
          simp only [A047393.P14045623607863787034.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [show k - 2 < k by omega]
        rw [hrec, ih (k - 2) (by omega)]
        have e : g k = g (k - 2) + 8 := by
          have h := hg2 (k - 2)
          rwa [show k - 2 + 2 = k by omega] at h
        rw [e]
  simp only [A047393, Nat.add_sub_cancel]
  rw [hnth n, hB n]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+2, xor(6, n)]` -/
theorem A047393.P5999298107008046836.correct : A047393.P5999298107008046836.Spec := by
  intro n
  simp only [P5999298107008046836.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  set p : ℕ → Prop := fun j => P5999298107008046836.f1 j < P5999298107008046836.f2 j with hp_def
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
    simp only [hp_def, P5999298107008046836.f1, P5999298107008046836.f2,
      SequenceMachineLib.memo_apply]
    rw [hx, hm8]
    interval_cases r <;> norm_num <;> omega
  have hpg : ∀ n, p (g n) := by
    intro n
    rw [hp_iff]
    have hm : (g n) % 8 = n % 2 := by
      simp only [hg_def]
      omega
    rw [hm]
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hp0 : p 0 := by
    rw [hp_iff]
    norm_num
  have hpair : ∀ m, Nat.count p (8 * m) = 2 * m ∧ Nat.count p (8 * m + 1) = 2 * m + 1 := by
    intro m
    induction m with
    | zero =>
      constructor <;> simp [Nat.count_succ, hp0]
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have h0 : p (8 * m) := by
        rw [hp_iff]
        have hm : (8 * m) % 8 = 0 := by omega
        rw [hm]
        exact Or.inl rfl
      have h1 : p (8 * m + 1) := by
        rw [hp_iff]
        have hm : (8 * m + 1) % 8 = 1 := by omega
        rw [hm]
        exact Or.inr rfl
      have h2 : ¬ p (8 * m + 2) := by
        rw [hp_iff]
        have hm : (8 * m + 2) % 8 = 2 := by omega
        rw [hm]
        norm_num
      have h3 : ¬ p (8 * m + 3) := by
        rw [hp_iff]
        have hm : (8 * m + 3) % 8 = 3 := by omega
        rw [hm]
        norm_num
      have h4 : ¬ p (8 * m + 4) := by
        rw [hp_iff]
        have hm : (8 * m + 4) % 8 = 4 := by omega
        rw [hm]
        norm_num
      have h5 : ¬ p (8 * m + 5) := by
        rw [hp_iff]
        have hm : (8 * m + 5) % 8 = 5 := by omega
        rw [hm]
        norm_num
      have h6 : ¬ p (8 * m + 6) := by
        rw [hp_iff]
        have hm : (8 * m + 6) % 8 = 6 := by omega
        rw [hm]
        norm_num
      have h7 : ¬ p (8 * m + 7) := by
        rw [hp_iff]
        have hm : (8 * m + 7) % 8 = 7 := by omega
        rw [hm]
        norm_num
      have h8 : p (8 * m + 8) := by
        rw [hp_iff]
        have hm : (8 * m + 8) % 8 = 0 := by omega
        rw [hm]
        exact Or.inl rfl
      have s1 : Nat.count p (8 * m + 1) = Nat.count p (8 * m) + 1 := by
        rw [Nat.count_succ]
        simp [h0]
      have s2 : Nat.count p (8 * m + 2) = Nat.count p (8 * m + 1) + 1 := by
        rw [show 8 * m + 2 = (8 * m + 1) + 1 by omega, Nat.count_succ]
        simp [h1]
      have s3 : Nat.count p (8 * m + 3) = Nat.count p (8 * m + 2) := by
        rw [show 8 * m + 3 = (8 * m + 2) + 1 by omega, Nat.count_succ]
        simp [h2]
      have s4 : Nat.count p (8 * m + 4) = Nat.count p (8 * m + 3) := by
        rw [show 8 * m + 4 = (8 * m + 3) + 1 by omega, Nat.count_succ]
        simp [h3]
      have s5 : Nat.count p (8 * m + 5) = Nat.count p (8 * m + 4) := by
        rw [show 8 * m + 5 = (8 * m + 4) + 1 by omega, Nat.count_succ]
        simp [h4]
      have s6 : Nat.count p (8 * m + 6) = Nat.count p (8 * m + 5) := by
        rw [show 8 * m + 6 = (8 * m + 5) + 1 by omega, Nat.count_succ]
        simp [h5]
      have s7 : Nat.count p (8 * m + 7) = Nat.count p (8 * m + 6) := by
        rw [show 8 * m + 7 = (8 * m + 6) + 1 by omega, Nat.count_succ]
        simp [h6]
      have s8 : Nat.count p (8 * m + 8) = Nat.count p (8 * m + 7) := by
        rw [show 8 * m + 8 = (8 * m + 7) + 1 by omega, Nat.count_succ]
        simp [h7]
      have s9 : Nat.count p (8 * m + 9) = Nat.count p (8 * m + 8) + 1 := by
        rw [show 8 * m + 9 = (8 * m + 8) + 1 by omega, Nat.count_succ]
        simp [h8]
      have e8 : Nat.count p (8 * m + 8) = Nat.count p (8 * m) + 2 := by
        rw [s8, s7, s6, s5, s4, s3, s2, s1]
      constructor
      · rw [show 8 * (m + 1) = 8 * m + 8 by omega, e8, ih1]
        omega
      · rw [show 8 * (m + 1) + 1 = 8 * m + 9 by omega, s9, e8, ih1]
        omega
  have hcount : ∀ n, Nat.count p (g n) = n := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have hg_eq : g (2 * q + 0) = 8 * q := by
        simp only [hg_def]
        omega
      rw [hg_eq]
      exact (hpair q).1
    · have hg_eq : g (2 * q + 1) = 8 * q + 1 := by
        simp only [hg_def]
        omega
      rw [hg_eq]
      exact (hpair q).2
  have hnth : ∀ n, Nat.nth p n = g n := by
    intro n
    have h : Nat.nth p (Nat.count p (g n)) = g n := Nat.nth_count (hpg n)
    rw [hcount n] at h
    exact h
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
        simp only [hg_def]
        omega
  simp only [A047393, Nat.add_sub_cancel]
  rw [hnth n, hB n]

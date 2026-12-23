import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[and(n, -7)]` -/
theorem A047393.P5253837332950571778.correct : A047393.P5253837332950571778.Spec := by
  intro n
  have hBstep : ∀ t, 2 ≤ t → A047393.P14045623607863787034.a t =
      A047393.P14045623607863787034.a (t - 2) + 8 := by
    intro t ht
    have hlen : ([0, 1] : List ℕ).length ≤ t := by simpa using ht
    have hrec := SequenceMachineLib.rec_of_le ([0, 1] : List ℕ)
      (fun n a => a (n - 2) + 8) hlen
    simp [show t - 2 < t by omega] at hrec
    exact hrec
  have hB0 : A047393.P14045623607863787034.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n a => a (n - 2) + 8) (n := 0) (by decide)
    exact h
  have hB1 : A047393.P14045623607863787034.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1] : List ℕ)
      (fun n a => a (n - 2) + 8) (n := 1) (by decide)
    exact h
  have hpair : ∀ k, A047393.P14045623607863787034.a (2 * k) = 8 * k ∧
      A047393.P14045623607863787034.a (2 * k + 1) = 8 * k + 1 := by
    intro k
    induction k with
    | zero => simp [hB0, hB1]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have h := hBstep (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at h
        rw [h, ih.1]
        ring
      · have h := hBstep (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] at h
        rw [h, ih.2]
        ring
  have hf : ∀ j, P5253837332950571778.f1 j =
      ((8 * (j / 8) + j % 2 : ℕ) : ℤ) := by
    intro j
    have hnat : Nat.ldiff j 6 = 8 * (j / 8) + j % 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_ldiff]
      by_cases hi : i < 3
      · interval_cases i <;>
          simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow,
            show (8 * (j / 8) + j % 2) % 2 = j % 2 by omega,
            show (8 * (j / 8) + j % 2) / 2 % 2 = 0 by omega,
            show (8 * (j / 8) + j % 2) / 4 % 2 = 0 by omega]
      · obtain ⟨t, rfl⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩
        have hpow : (2 : ℕ) ^ (t + 3) = 8 * 2 ^ t := by
          rw [pow_add]
          ring
        have hdivR : (8 * (j / 8) + j % 2) / 2 ^ (t + 3) = j / 8 / 2 ^ t := by
          rw [hpow, ← Nat.div_div_eq_div_mul]
          congr 1
          omega
        have hdivJ : j / 2 ^ (t + 3) = j / 8 / 2 ^ t := by
          rw [hpow, ← Nat.div_div_eq_div_mul]
        have h6div : 6 / 2 ^ (t + 3) = 0 := by
          apply Nat.div_eq_of_lt
          rw [hpow]
          have htpos : 0 < 2 ^ t := by positivity
          omega
        simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hdivR, hdivJ, h6div]
    simp only [P5253837332950571778.f1, SequenceMachineLib.memo_apply]
    rw [show (-7 : ℤ) = Int.negSucc 6 from rfl]
    show ((Nat.ldiff j 6 : ℕ) : ℤ) = ((8 * (j / 8) + j % 2 : ℕ) : ℤ)
    rw [hnat]
  have hp_iff : ∀ j, (∀ l < j, P5253837332950571778.f1 l <
      P5253837332950571778.f1 j) ↔ (j % 8 = 0 ∨ j % 8 = 1) := by
    intro j
    constructor
    · intro hj
      by_contra hcon
      push_neg at hcon
      have hlt : 8 * (j / 8) + j % 2 < j := by omega
      have hlj := hj (8 * (j / 8) + j % 2) hlt
      simp only [hf] at hlj
      have hl8 : (8 * (j / 8) + j % 2) / 8 = j / 8 := by omega
      have hl2 : (8 * (j / 8) + j % 2) % 2 = j % 2 := by omega
      rw [hl8, hl2] at hlj
      omega
    · intro hj l hl
      simp only [hf]
      omega
  have hcount_all : ∀ m, Nat.count (fun j => ∀ l < j,
      P5253837332950571778.f1 l < P5253837332950571778.f1 j) m =
      2 * (m / 8) + min (m % 8) 2 := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp_iff]
      split_ifs <;> omega
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst hk
    have hnth : Nat.nth (fun j => ∀ l < j, P5253837332950571778.f1 l <
        P5253837332950571778.f1 j) (2 * k) = 8 * k := by
      have hrec : ∀ l < 8 * k, P5253837332950571778.f1 l <
          P5253837332950571778.f1 (8 * k) :=
        (hp_iff (8 * k)).mpr (Or.inl (by omega))
      have hcount : Nat.count (fun j => ∀ l < j, P5253837332950571778.f1 l <
          P5253837332950571778.f1 j) (8 * k) = 2 * k := by
        rw [hcount_all]
        omega
      have h := Nat.nth_count (p := fun j => ∀ l < j,
        P5253837332950571778.f1 l < P5253837332950571778.f1 j) hrec
      rw [hcount] at h
      exact h
    have hval : P5253837332950571778.a (2 * k) = ((8 * k : ℕ) : ℤ) := by
      simp only [P5253837332950571778.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth]
      rw [hf]
      have hkk : 8 * ((8 * k) / 8) + (8 * k) % 2 = 8 * k := by omega
      rw [hkk]
    rw [hval]
    show ((8 * k : ℕ) : ℤ) =
      ((A047393.P14045623607863787034.a (2 * k) : ℤ))
    rw [(hpair k).1]
  · subst hk
    have hnth : Nat.nth (fun j => ∀ l < j, P5253837332950571778.f1 l <
        P5253837332950571778.f1 j) (2 * k + 1) = 8 * k + 1 := by
      have hrec : ∀ l < 8 * k + 1, P5253837332950571778.f1 l <
          P5253837332950571778.f1 (8 * k + 1) :=
        (hp_iff (8 * k + 1)).mpr (Or.inr (by omega))
      have hcount : Nat.count (fun j => ∀ l < j, P5253837332950571778.f1 l <
          P5253837332950571778.f1 j) (8 * k + 1) = 2 * k + 1 := by
        rw [hcount_all]
        omega
      have h := Nat.nth_count (p := fun j => ∀ l < j,
        P5253837332950571778.f1 l < P5253837332950571778.f1 j) hrec
      rw [hcount] at h
      exact h
    have hval : P5253837332950571778.a (2 * k + 1) = ((8 * k + 1 : ℕ) : ℤ) := by
      simp only [P5253837332950571778.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth]
      rw [hf]
      have hkk : 8 * ((8 * k + 1) / 8) + (8 * k + 1) % 2 = 8 * k + 1 := by omega
      rw [hkk]
    rw [hval]
    show ((8 * k + 1 : ℕ) : ℤ) =
      ((A047393.P14045623607863787034.a (2 * k + 1) : ℤ))
    rw [(hpair k).2]

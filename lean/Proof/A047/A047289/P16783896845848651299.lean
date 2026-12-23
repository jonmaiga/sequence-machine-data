import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[4*n+1]-char[3*n]+1+n` -/
theorem A047289.P16783896845848651299.correct : A047289.P16783896845848651299.Spec := by
  classical
  have hf1 : ∀ k, P16783896845848651299.f1 k = 4 * k + 1 := by
    intro k
    simp only [P16783896845848651299.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ k, P16783896845848651299.f2 k = 3 * k := by
    intro k
    simp only [P16783896845848651299.f2, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x, (∀ j, P16783896845848651299.f1 j ≠ x) ↔ x % 4 ≠ 1 := by
    intro x
    constructor
    · intro h hmod
      apply h (x / 4)
      rw [hf1]
      omega
    · intro hmod j hj
      rw [hf1] at hj
      apply hmod
      omega
  have hp_at0 : ∀ q, ∀ j, P16783896845848651299.f1 j ≠ 4 * q :=
    fun q => (hp_iff _).mpr (by omega)
  have hp_not1 : ∀ q, ¬ ∀ j, P16783896845848651299.f1 j ≠ 4 * q + 1 := by
    intro q h
    have h2 := (hp_iff _).mp h
    omega
  have hp_at2 : ∀ q, ∀ j, P16783896845848651299.f1 j ≠ 4 * q + 2 :=
    fun q => (hp_iff _).mpr (by omega)
  have hp_at3 : ∀ q, ∀ j, P16783896845848651299.f1 j ≠ 4 * q + 3 :=
    fun q => (hp_iff _).mpr (by omega)
  have hstep0 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 1) =
      Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q) + 1 := by
    intro q
    rw [Nat.count_succ, if_pos (hp_at0 q)]
  have hstep1 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 2) =
      Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 1) := by
    intro q
    rw [show 4 * q + 2 = (4 * q + 1) + 1 by ring, Nat.count_succ, if_neg (hp_not1 q), Nat.add_zero]
  have hstep2 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 3) =
      Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 2) + 1 := by
    intro q
    rw [show 4 * q + 3 = (4 * q + 2) + 1 by ring, Nat.count_succ, if_pos (hp_at2 q)]
  have hstep3 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 4) =
      Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 3) + 1 := by
    intro q
    rw [show 4 * q + 4 = (4 * q + 3) + 1 by ring, Nat.count_succ, if_pos (hp_at3 q)]
  have hcount0 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q) = 3 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) = 4 * q + 4 by ring, hstep3 q, hstep2 q, hstep1 q, hstep0 q, ih]
      ring
  have hcount2 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 2) = 3 * q + 1 := by
    intro q
    rw [hstep1 q, hstep0 q, hcount0 q]
  have hcount3 : ∀ q, Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 3) = 3 * q + 2 := by
    intro q
    rw [hstep2 q, hstep1 q, hstep0 q, hcount0 q]
  have hnth0 : ∀ q, SequenceMachineLib.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (3 * q) = 4 * q := by
    intro q
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q)) = 4 * q :=
      Nat.nth_count (hp_at0 q)
    rw [hcount0 q] at h
    exact h
  have hnth1 : ∀ q, SequenceMachineLib.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (3 * q + 1) = 4 * q + 2 := by
    intro q
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 2)) = 4 * q + 2 :=
      Nat.nth_count (hp_at2 q)
    rw [hcount2 q] at h
    exact h
  have hnth2 : ∀ q, SequenceMachineLib.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (3 * q + 2) = 4 * q + 3 := by
    intro q
    rw [SequenceMachineLib.nth_eq]
    have h : Nat.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) (4 * q + 3)) = 4 * q + 3 :=
      Nat.nth_count (hp_at3 q)
    rw [hcount3 q] at h
    exact h
  have ha_eq : ∀ k, P16783896845848651299.a k =
      (SequenceMachineLib.nth (fun x => ∀ j, P16783896845848651299.f1 j ≠ x) k : ℤ) -
      ((if ∃ j, P16783896845848651299.f2 j = k then 1 else 0 : ℕ) : ℤ) + 1 + (k : ℤ) := by
    intro k
    simp only [P16783896845848651299.a, SequenceMachineLib.memo_apply]
  have hnex1 : ∀ q, ¬ ∃ j, P16783896845848651299.f2 j = 3 * q + 1 := by
    rintro q ⟨j, hj⟩
    rw [hf2 j] at hj
    omega
  have hnex2 : ∀ q, ¬ ∃ j, P16783896845848651299.f2 j = 3 * q + 2 := by
    rintro q ⟨j, hj⟩
    rw [hf2 j] at hj
    omega
  have ha0 : ∀ q, P16783896845848651299.a (3 * q) = 7 * (q : ℤ) := by
    intro q
    rw [ha_eq (3 * q), hnth0 q, if_pos ⟨q, hf2 q⟩]
    push_cast
    ring
  have ha1 : ∀ q, P16783896845848651299.a (3 * q + 1) = 7 * (q : ℤ) + 4 := by
    intro q
    rw [ha_eq (3 * q + 1), hnth1 q, if_neg (hnex1 q)]
    push_cast
    ring
  have ha2 : ∀ q, P16783896845848651299.a (3 * q + 2) = 7 * (q : ℤ) + 6 := by
    intro q
    rw [ha_eq (3 * q + 2), hnth2 q, if_neg (hnex2 q)]
    push_cast
    ring
  have ha_val0 : P16783896845848651299.a 0 = 0 := by simpa using ha0 0
  have ha_val1 : P16783896845848651299.a 1 = 4 := by simpa using ha1 0
  have ha_val2 : P16783896845848651299.a 2 = 6 := by simpa using ha2 0
  have ha_val3 : P16783896845848651299.a 3 = 7 := by simpa using ha0 1
  have hR_val0 : A047289.P5125561655512386469.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hR_val1 : A047289.P5125561655512386469.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hR_val2 : A047289.P5125561655512386469.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hR_val3 : A047289.P5125561655512386469.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hRrec : ∀ n, 4 ≤ n → A047289.P5125561655512386469.a n =
      A047289.P5125561655512386469.a (n - 1) +
      A047289.P5125561655512386469.a (n - 3) -
      A047289.P5125561655512386469.a (n - 4) := by
    intro n hn
    have hle : ([0, 4, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    simp only [A047289.P5125561655512386469.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hA : ∀ n, A047289 (n + 1) = A047289.P5125561655512386469.a n := by
    intro n
    simp [A047289]
  intro n
  rw [hA n]
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn4 : n < 4
  · interval_cases n <;> simp [ha_val0, ha_val1, ha_val2, ha_val3, hR_val0, hR_val1, hR_val2, hR_val3]
  · have hn4' : 4 ≤ n := by omega
    obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have hn_eq' : n = 3 * q := by omega
      subst hn_eq'
      have hq : 2 ≤ q := by omega
      have cq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        simp
      have cq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ q by omega)]
        simp
      have ha_rec : P16783896845848651299.a (3 * q) =
          P16783896845848651299.a (3 * q - 1) + P16783896845848651299.a (3 * q - 3) -
          P16783896845848651299.a (3 * q - 4) := by
        rw [show 3 * q - 1 = 3 * (q - 1) + 2 by omega, show 3 * q - 3 = 3 * (q - 1) by omega,
          show 3 * q - 4 = 3 * (q - 2) + 2 by omega, ha0 q, ha2 (q - 1), ha0 (q - 1), ha2 (q - 2), cq1, cq2]
        ring
      rw [ha_rec, hRrec (3 * q) (by omega), ih (3 * q - 1) (by omega), ih (3 * q - 3) (by omega), ih (3 * q - 4) (by omega)]
    · subst hn_eq
      have hq : 1 ≤ q := by omega
      have cq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        simp
      have ha_rec : P16783896845848651299.a (3 * q + 1) =
          P16783896845848651299.a (3 * q + 1 - 1) + P16783896845848651299.a (3 * q + 1 - 3) -
          P16783896845848651299.a (3 * q + 1 - 4) := by
        rw [show 3 * q + 1 - 1 = 3 * q by omega, show 3 * q + 1 - 3 = 3 * (q - 1) + 1 by omega,
          show 3 * q + 1 - 4 = 3 * (q - 1) by omega, ha1 q, ha0 q, ha1 (q - 1), ha0 (q - 1), cq1]
        ring
      rw [ha_rec, hRrec (3 * q + 1) (by omega), ih (3 * q + 1 - 1) (by omega), ih (3 * q + 1 - 3) (by omega), ih (3 * q + 1 - 4) (by omega)]
    · subst hn_eq
      have hq : 1 ≤ q := by omega
      have cq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ q by omega)]
        simp
      have ha_rec : P16783896845848651299.a (3 * q + 2) =
          P16783896845848651299.a (3 * q + 2 - 1) + P16783896845848651299.a (3 * q + 2 - 3) -
          P16783896845848651299.a (3 * q + 2 - 4) := by
        rw [show 3 * q + 2 - 1 = 3 * q + 1 by omega, show 3 * q + 2 - 3 = 3 * (q - 1) + 2 by omega,
          show 3 * q + 2 - 4 = 3 * (q - 1) + 1 by omega, ha2 q, ha1 q, ha2 (q - 1), ha1 (q - 1), cq1]
        ring
      rw [ha_rec, hRrec (3 * q + 2) (by omega), ih (3 * q + 2 - 1) (by omega), ih (3 * q + 2 - 3) (by omega), ih (3 * q + 2 - 4) (by omega)]

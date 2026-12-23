import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, 3*n)-1]` -/
theorem A047251.P3874980423032080260.correct : A047251.P3874980423032080260.Spec := by
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf_even : ∀ k : ℕ, P3874980423032080260.f1 (2 * k) = (6 * k : ℤ) := by
    intro k
    have hmod : (3 * (2 * k)) % 2 = 0 := by omega
    simp only [P3874980423032080260.f1, SequenceMachineLib.memo_apply]
    rw [hlor, hmod]
    omega
  have hf_odd : ∀ k : ℕ, P3874980423032080260.f1 (2 * k + 1) = (6 * k + 2 : ℤ) := by
    intro k
    have hmod : (3 * (2 * k + 1)) % 2 = 1 := by omega
    simp only [P3874980423032080260.f1, SequenceMachineLib.memo_apply]
    rw [hlor, hmod]
    omega
  have hp_iff : ∀ x : ℕ,
      (∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) ↔ x % 6 ≠ 0 ∧ x % 6 ≠ 2 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 6))
        rw [hf_even]
        omega
      · intro hx
        apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        omega
    · intro hx j
      have hx0 := hx.1
      have hx2 := hx.2
      obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · rw [hf_even]
        intro heq
        omega
      · rw [hf_odd]
        intro heq
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) m =
        m - (m + 5) / 6 - (m + 3) / 6 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      obtain ⟨k, r, hr, hm⟩ : ∃ k r, r < 6 ∧ m = 6 * k + r :=
        ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), by omega⟩
      subst hm
      by_cases hpm : ∀ j, P3874980423032080260.f1 j ≠ ((6 * k + r : ℕ) : ℤ)
      · have hmod := (hp_iff _).mp hpm
        have hmod1 := hmod.1
        have hmod2 := hmod.2
        rw [if_pos hpm]
        interval_cases r <;> omega
      · have hmod_or : (6 * k + r) % 6 = 0 ∨ (6 * k + r) % 6 = 2 := by
          by_contra hc
          push_neg at hc
          exact hpm ((hp_iff _).mpr hc)
        rw [if_neg hpm]
        interval_cases r <;> omega
  have ha_eq : ∀ k : ℕ, P3874980423032080260.a k =
      Nat.nth (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P3874980423032080260.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have haE : ∀ n : ℕ, P3874980423032080260.a n =
      5 * (n / 4) + (n % 4) + 1 + (n + 3) / 4 := by
    intro n
    rw [ha_eq n]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have hE : 5 * ((4 * q + 0) / 4) + ((4 * q + 0) % 4) + 1 +
          (((4 * q + 0) + 3) / 4) = 6 * q + 1 := by omega
      have hpE : ∀ j, P3874980423032080260.f1 j ≠
          ((5 * ((4 * q + 0) / 4) + ((4 * q + 0) % 4) + 1 +
            (((4 * q + 0) + 3) / 4) : ℕ) : ℤ) := by
        rw [hE]
        apply (hp_iff _).mpr
        constructor <;> omega
      have hcountE : Nat.count (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ))
          (5 * ((4 * q + 0) / 4) + ((4 * q + 0) % 4) + 1 +
            (((4 * q + 0) + 3) / 4)) = 4 * q + 0 := by
        rw [hE, hcount]
        omega
      have h := Nat.nth_count
        (p := fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) hpE
      rw [hcountE] at h
      exact h
    · have hE : 5 * ((4 * q + 1) / 4) + ((4 * q + 1) % 4) + 1 +
          (((4 * q + 1) + 3) / 4) = 6 * q + 3 := by omega
      have hpE : ∀ j, P3874980423032080260.f1 j ≠
          ((5 * ((4 * q + 1) / 4) + ((4 * q + 1) % 4) + 1 +
            (((4 * q + 1) + 3) / 4) : ℕ) : ℤ) := by
        rw [hE]
        apply (hp_iff _).mpr
        constructor <;> omega
      have hcountE : Nat.count (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ))
          (5 * ((4 * q + 1) / 4) + ((4 * q + 1) % 4) + 1 +
            (((4 * q + 1) + 3) / 4)) = 4 * q + 1 := by
        rw [hE, hcount]
        omega
      have h := Nat.nth_count
        (p := fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) hpE
      rw [hcountE] at h
      exact h
    · have hE : 5 * ((4 * q + 2) / 4) + ((4 * q + 2) % 4) + 1 +
          (((4 * q + 2) + 3) / 4) = 6 * q + 4 := by omega
      have hpE : ∀ j, P3874980423032080260.f1 j ≠
          ((5 * ((4 * q + 2) / 4) + ((4 * q + 2) % 4) + 1 +
            (((4 * q + 2) + 3) / 4) : ℕ) : ℤ) := by
        rw [hE]
        apply (hp_iff _).mpr
        constructor <;> omega
      have hcountE : Nat.count (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ))
          (5 * ((4 * q + 2) / 4) + ((4 * q + 2) % 4) + 1 +
            (((4 * q + 2) + 3) / 4)) = 4 * q + 2 := by
        rw [hE, hcount]
        omega
      have h := Nat.nth_count
        (p := fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) hpE
      rw [hcountE] at h
      exact h
    · have hE : 5 * ((4 * q + 3) / 4) + ((4 * q + 3) % 4) + 1 +
          (((4 * q + 3) + 3) / 4) = 6 * q + 5 := by omega
      have hpE : ∀ j, P3874980423032080260.f1 j ≠
          ((5 * ((4 * q + 3) / 4) + ((4 * q + 3) % 4) + 1 +
            (((4 * q + 3) + 3) / 4) : ℕ) : ℤ) := by
        rw [hE]
        apply (hp_iff _).mpr
        constructor <;> omega
      have hcountE : Nat.count (fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ))
          (5 * ((4 * q + 3) / 4) + ((4 * q + 3) % 4) + 1 +
            (((4 * q + 3) + 3) / 4)) = 4 * q + 3 := by
        rw [hE, hcount]
        omega
      have h := Nat.nth_count
        (p := fun x => ∀ j, P3874980423032080260.f1 j ≠ (x : ℤ)) hpE
      rw [hcountE] at h
      exact h
  have hbF : ∀ m : ℕ, A047251.P12400982931357912050.a m =
      ((5 * (m / 4) + (m % 4) + 1 + (m + 3) / 4 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      by_cases hm : m < 4
      · interval_cases m <;>
          norm_num [A047251.P12400982931357912050.a, SequenceMachineLib.rec_of_lt]
      · have hm4 : 4 ≤ m := by omega
        have hbrec : A047251.P12400982931357912050.a m =
            2 * A047251.P12400982931357912050.a (m - 1) -
              2 * A047251.P12400982931357912050.a (m - 2) +
              2 * A047251.P12400982931357912050.a (m - 3) -
              A047251.P12400982931357912050.a (m - 4) := by
          have hlen : ([1, 3, 4, 5] : List ℤ).length ≤ m := hm4
          have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ)
            (fun m a => 2 * a (m - 1) - 2 * a (m - 2) + 2 * a (m - 3) - a (m - 4)) hlen
          have h1 : m - 1 < m := by omega
          have h2 : m - 2 < m := by omega
          have h3 : m - 3 < m := by omega
          have h4 : m - 4 < m := by omega
          simp [A047251.P12400982931357912050.a, h1, h2, h3, h4] at h ⊢
          exact h
        rw [hbrec, IH (m - 1) (by omega), IH (m - 2) (by omega),
          IH (m - 3) (by omega), IH (m - 4) (by omega)]
        push_cast
        omega
  intro n
  have hrhs : A047251 (n + 1) = A047251.P12400982931357912050.a n := by
    simp [A047251]
  rw [haE n, hrhs, hbF n]

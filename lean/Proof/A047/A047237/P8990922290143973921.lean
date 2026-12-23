import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*n-gcd(9, 1-n)]` -/
theorem A047237.P8990922290143973921.correct : A047237.P8990922290143973921.Spec := by
  classical
  intro n
  have hf : ∀ j : ℕ, P8990922290143973921.f1 j =
      2 * (j : ℤ) - ((Int.gcd 9 (1 - (j : ℤ))) : ℤ) := by
    intro j
    simp [P8990922290143973921.f1]
  have habs : ∀ j : ℕ, j ≠ 0 → (1 - (j : ℤ)).natAbs = j - 1 := by
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    have he : (1 - ((k + 1 : ℕ) : ℤ)) = -((k : ℤ)) := by
      push_cast
      ring
    rw [he]
    simp
  have hgcd_eq : ∀ j : ℕ, j ≠ 0 →
      Int.gcd 9 (1 - (j : ℤ)) = Nat.gcd 9 ((j - 1) % 9) := by
    intro j hj
    have h1 : Int.gcd 9 (1 - (j : ℤ)) = Nat.gcd 9 (j - 1) := by
      simp [Int.gcd, habs j hj]
    rw [h1, Nat.gcd_rec, Nat.gcd_comm]
  have hmaster : ∀ j : ℕ,
      (Int.gcd 9 (1 - (j : ℤ)) = 1 ∧ j % 3 ≠ 1) ∨
        ((Int.gcd 9 (1 - (j : ℤ)) = 3 ∨ Int.gcd 9 (1 - (j : ℤ)) = 9) ∧ j % 3 = 1) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      refine Or.inl ⟨?_, by simp⟩
      norm_num [Int.gcd]
    · rw [hgcd_eq j hj0]
      have hlt : (j - 1) % 9 < 9 := Nat.mod_lt _ (by norm_num)
      interval_cases h : (j - 1) % 9 <;> norm_num [h] <;> omega
  have hg1_of : ∀ j : ℕ, j % 3 ≠ 1 → Int.gcd 9 (1 - (j : ℤ)) = 1 := by
    intro j hj
    rcases hmaster j with ⟨h, -⟩ | ⟨-, hmod⟩
    · exact h
    · exfalso
      omega
  have hhit : ∀ x : ℕ, x % 6 = 3 ∨ x % 6 = 5 →
      P8990922290143973921.f1 ((x + 1) / 2) = (x : ℤ) := by
    intro x hx
    have hj3 : ((x + 1) / 2) % 3 ≠ 1 := by omega
    have hg := hg1_of ((x + 1) / 2) hj3
    rw [hf ((x + 1) / 2), hg]
    simp only [Nat.cast_one]
    omega
  have hiff : ∀ x : ℕ, (∀ j, P8990922290143973921.f1 j ≠ (x : ℤ)) ↔
      x % 6 ≠ 3 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        exact hx ((x + 1) / 2) (hhit x (Or.inl hmod))
      · intro hmod
        exact hx ((x + 1) / 2) (hhit x (Or.inr hmod))
    · intro hx j hj
      rw [hf j] at hj
      rcases hmaster j with ⟨hg, hj3⟩ | ⟨hg, hj3⟩
      · simp only [hg, Nat.cast_one] at hj
        omega
      · rcases hg with hg | hg <;> simp only [hg, Nat.cast_one] at hj <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P8990922290143973921.f1 j ≠ (x : ℤ)) m =
        (m + 1) / 2 + (m + 4) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P8990922290143973921.f1 j ≠ (m : ℤ)
      · rw [if_pos hp]
        obtain ⟨hm1, hm2⟩ := (hiff m).mp hp
        omega
      · rw [if_neg hp]
        have hm : m % 6 = 3 ∨ m % 6 = 5 := by
          by_contra hcon
          push_neg at hcon
          exact hp ((hiff m).mpr hcon)
        omega
  have hb0 : P11499323888522605392.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) (n := 0) (by norm_num)
    simpa [P11499323888522605392.a] using h
  have hb1 : P11499323888522605392.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) (n := 1) (by norm_num)
    simpa [P11499323888522605392.a] using h
  have hb2 : P11499323888522605392.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) (n := 2) (by norm_num)
    simpa [P11499323888522605392.a] using h
  have hb3 : P11499323888522605392.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) (n := 3) (by norm_num)
    simpa [P11499323888522605392.a] using h
  have hb_rec : ∀ m, 4 ≤ m →
      P11499323888522605392.a m = P11499323888522605392.a (m - 4) + 6 := by
    intro m hm
    have hle : [0, 1, 2, 4].length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le [0, 1, 2, 4]
      (fun n a => a (n - 4) + 6) hle
    have hlt : m - 4 < m := by omega
    simpa [P11499323888522605392.a, hlt] using h
  have hb_form : ∀ m, P11499323888522605392.a m =
      6 * (m / 4) + (if m % 4 = 0 then 0 else if m % 4 = 1 then 1 else
        if m % 4 = 2 then 2 else 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm4 : m < 4
      · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
      · push_neg at hm4
        have hlt : m - 4 < m := by omega
        have ih' := ih (m - 4) hlt
        rw [hb_rec m hm4, ih']
        have hdiv : (m - 4) / 4 = m / 4 - 1 := by omega
        have hmod : (m - 4) % 4 = m % 4 := by omega
        rw [hdiv, hmod]
        omega
  have hb_key : (P11499323888522605392.a n) % 6 ≠ 3 ∧
      (P11499323888522605392.a n) % 6 ≠ 5 ∧
      ((P11499323888522605392.a n) + 1) / 2 +
        ((P11499323888522605392.a n) + 4) / 6 = n := by
    have hform := hb_form n
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · simp [hr] at hform
      refine ⟨by omega, by omega, by omega⟩
    · simp [hr] at hform
      refine ⟨by omega, by omega, by omega⟩
    · simp [hr] at hform
      refine ⟨by omega, by omega, by omega⟩
    · simp [hr] at hform
      refine ⟨by omega, by omega, by omega⟩
  have hp_b : ∀ j, P8990922290143973921.f1 j ≠
      ((P11499323888522605392.a n : ℕ) : ℤ) :=
    (hiff _).mpr ⟨hb_key.1, hb_key.2.1⟩
  have hcount_b : Nat.count
      (fun x : ℕ => ∀ j, P8990922290143973921.f1 j ≠ (x : ℤ))
      (P11499323888522605392.a n) = n := by
    rw [hcount]
    exact hb_key.2.2
  have hnth : Nat.nth
      (fun x : ℕ => ∀ j, P8990922290143973921.f1 j ≠ (x : ℤ)) n =
      P11499323888522605392.a n := by
    have h := Nat.nth_count (p :=
      fun x : ℕ => ∀ j, P8990922290143973921.f1 j ≠ (x : ℤ)) hp_b
    rw [hcount_b] at h
    exact h
  have ha : P8990922290143973921.a n = P11499323888522605392.a n := by
    simp only [P8990922290143973921.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047237 (n + 1) =
      ((P11499323888522605392.a n : ℕ) : ℤ) := by
    simp [A047237]
  rw [ha, hRHS]

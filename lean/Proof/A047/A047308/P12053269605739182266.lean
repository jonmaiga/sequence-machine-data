import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=1, a(1)=2` -/
theorem A047308.P12053269605739182266.correct : A047308.P12053269605739182266.Spec := by
  intro n
  classical
  have hf0 : P12053269605739182266.f1 0 = 1 := by
    simp [P12053269605739182266.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : P12053269605739182266.f1 1 = 2 := by
    simp [P12053269605739182266.f1, SequenceMachineLib.rec_of_lt]
  have hrec : ∀ m : ℕ, 2 ≤ m →
      P12053269605739182266.f1 m = 7 + P12053269605739182266.f1 (m - 2) := by
    intro m hm
    have h := @SequenceMachineLib.rec_of_le ℕ _ [1, 2]
      (fun n f => 7 + f (n - 2)) m (by simpa using hm)
    simpa [P12053269605739182266.f1, show m - 2 < m by omega] using h
  have hf_even : ∀ k : ℕ, P12053269605739182266.f1 (2 * k) = 7 * k + 1 := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, hrec _ (by omega),
          show 2 * k + 2 - 2 = 2 * k by omega, ih]
        ring
  have hf_odd : ∀ k : ℕ, P12053269605739182266.f1 (2 * k + 1) = 7 * k + 2 := by
    intro k
    induction k with
    | zero => simp [hf1]
    | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hrec _ (by omega),
          show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega, ih]
        ring
  have hmem : ∀ x : ℕ, (∀ j : ℕ, P12053269605739182266.f1 j ≠ x) ↔
      x % 7 ≠ 1 ∧ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        exact h (2 * ((x - 1) / 7)) (by rw [hf_even]; omega)
      · intro hx
        exact h (2 * (x / 7) + 1) (by rw [hf_odd]; omega)
    · intro h j hj
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hjk : P12053269605739182266.f1 j = 7 * k + 1 := by
          rw [hk, show k + k = 2 * k by ring]
          exact hf_even k
        have hx : x % 7 = 1 := by omega
        exact h.1 hx
      · have hjk : P12053269605739182266.f1 j = 7 * k + 2 := by
          rw [hk]
          exact hf_odd k
        have hx : x % 7 = 2 := by omega
        exact h.2 hx
  have hpb : ∀ m : ℕ, ∀ j : ℕ,
      P12053269605739182266.f1 j ≠ m + 2 * ((m + 4) / 5) := by
    intro m
    obtain ⟨q, r, hr, hm⟩ : ∃ q r : ℕ, r < 5 ∧ m = 5 * q + r :=
      ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hm
    interval_cases r <;> apply (hmem _).mpr <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
        (m + 2 * ((m + 4) / 5)) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        obtain ⟨q, r, hr, hm⟩ : ∃ q r : ℕ, r < 5 ∧ m = 5 * q + r :=
          ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num), by omega⟩
        subst hm
        interval_cases r
        · have ecur : (5 * q + 0) + 2 * ((5 * q + 0 + 4) / 5) = 7 * q := by omega
          have enext : (5 * q + 0 + 1) + 2 * ((5 * q + 0 + 1 + 4) / 5) =
              7 * q + 3 := by omega
          rw [enext]
          rw [ecur] at ih
          have hp0 : ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q :=
            (hmem _).2 (by omega)
          have hp1 : ¬ ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 1 := by
            rw [hmem]; omega
          have hp2 : ¬ ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 2 := by
            rw [hmem]; omega
          have c1 : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 1) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q) + 1 := by
            rw [show 7 * q + 1 = (7 * q) + 1 by ring, Nat.count_succ]
            simp [hp0]
          have c2 : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 2) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 1) := by
            rw [show 7 * q + 2 = (7 * q + 1) + 1 by ring, Nat.count_succ]
            simp [hp1]
          have c3 : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 3) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 2) := by
            rw [show 7 * q + 3 = (7 * q + 2) + 1 by ring, Nat.count_succ]
            simp [hp2]
          omega
        · have ecur : (5 * q + 1) + 2 * ((5 * q + 1 + 4) / 5) = 7 * q + 3 := by omega
          have enext : (5 * q + 1 + 1) + 2 * ((5 * q + 1 + 1 + 4) / 5) =
              7 * q + 4 := by omega
          rw [enext]
          rw [ecur] at ih
          have hpcur : ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 3 :=
            (hmem _).2 (by omega)
          have cstep : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 4) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 3) + 1 := by
            rw [show 7 * q + 4 = (7 * q + 3) + 1 by ring, Nat.count_succ]
            simp [hpcur]
          omega
        · have ecur : (5 * q + 2) + 2 * ((5 * q + 2 + 4) / 5) = 7 * q + 4 := by omega
          have enext : (5 * q + 2 + 1) + 2 * ((5 * q + 2 + 1 + 4) / 5) =
              7 * q + 5 := by omega
          rw [enext]
          rw [ecur] at ih
          have hpcur : ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 4 :=
            (hmem _).2 (by omega)
          have cstep : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 5) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 4) + 1 := by
            rw [show 7 * q + 5 = (7 * q + 4) + 1 by ring, Nat.count_succ]
            simp [hpcur]
          omega
        · have ecur : (5 * q + 3) + 2 * ((5 * q + 3 + 4) / 5) = 7 * q + 5 := by omega
          have enext : (5 * q + 3 + 1) + 2 * ((5 * q + 3 + 1 + 4) / 5) =
              7 * q + 6 := by omega
          rw [enext]
          rw [ecur] at ih
          have hpcur : ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 5 :=
            (hmem _).2 (by omega)
          have cstep : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 6) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 5) + 1 := by
            rw [show 7 * q + 6 = (7 * q + 5) + 1 by ring, Nat.count_succ]
            simp [hpcur]
          omega
        · have ecur : (5 * q + 4) + 2 * ((5 * q + 4 + 4) / 5) = 7 * q + 6 := by omega
          have enext : (5 * q + 4 + 1) + 2 * ((5 * q + 4 + 1 + 4) / 5) =
              7 * q + 7 := by omega
          rw [enext]
          rw [ecur] at ih
          have hpcur : ∀ j : ℕ, P12053269605739182266.f1 j ≠ 7 * q + 6 :=
            (hmem _).2 (by omega)
          have cstep : Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 7) =
              Nat.count (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x)
                (7 * q + 6) + 1 := by
            rw [show 7 * q + 7 = (7 * q + 6) + 1 by ring, Nat.count_succ]
            simp [hpcur]
          omega
  have hnth : Nat.nth (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x) n =
      n + 2 * ((n + 4) / 5) := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x) (hpb n)
    rw [hcount n] at h
    exact h
  have ha : P12053269605739182266.a n =
      Nat.nth (fun x => ∀ j : ℕ, P12053269605739182266.f1 j ≠ x) n := by
    simp [P12053269605739182266.a, SequenceMachineLib.nth_eq]
  have hceil : ⌈(n : ℚ) / 5⌉ = (((n + 4) / 5 : ℕ) : ℤ) := by
    have hupQ : (n : ℚ) ≤ 5 * ((((n + 4) / 5 : ℕ) : ℤ) : ℚ) := by
      have hup : n ≤ 5 * ((n + 4) / 5) := by omega
      push_cast
      exact_mod_cast hup
    have hlowQ : 5 * ((((n + 4) / 5 : ℕ) : ℤ) : ℚ) < (n : ℚ) + 5 := by
      have hlow : 5 * ((n + 4) / 5) < n + 5 := by omega
      push_cast
      exact_mod_cast hlow
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩ <;> linarith
  rw [ha, hnth]
  simp only [A047308, A047308.P17500574212671478449.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hceil]
  push_cast
  ring

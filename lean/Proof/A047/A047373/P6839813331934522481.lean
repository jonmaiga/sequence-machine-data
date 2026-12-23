import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047348(n+1)+2]` -/
theorem A047373.P6839813331934522481.correct : A047373.P6839813331934522481.Spec := by
  classical
  have hB0 : P12421009453321775014.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 0) (by decide)
    simpa [P12421009453321775014.a] using h
  have hB1 : P12421009453321775014.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 1) (by decide)
    simpa [P12421009453321775014.a] using h
  have hB2 : P12421009453321775014.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 2) (by decide)
    simpa [P12421009453321775014.a] using h
  have hB3 : P12421009453321775014.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 3) (by decide)
    simpa [P12421009453321775014.a] using h
  have hB4 : P12421009453321775014.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := 4) (by decide)
    simpa [P12421009453321775014.a] using h
  have hBstep : ∀ n, P12421009453321775014.a (n + 5) = P12421009453321775014.a n + 7 := by
    intro n
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := n + 5)
      (show [0, 1, 2, 3, 5].length ≤ n + 5 from Nat.le_add_left 5 n)
    have hlt : n < n + 5 := by omega
    simpa [P12421009453321775014.a, hlt] using h
  have hD0 : A047348.P8293776699486499960.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by decide)
    simpa [A047348.P8293776699486499960.a] using h
  have hDrec : ∀ n, 1 ≤ n →
      A047348.P8293776699486499960.a n =
        (7 * (n + 1) : ℤ) - A047348.P8293776699486499960.a (n - 1) - 8 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n)
      (show [2].length ≤ n from hn)
    have hlt : n - 1 < n := by omega
    simpa [A047348.P8293776699486499960.a, hlt] using h
  have hD1 : A047348.P8293776699486499960.a 1 = 4 := by
    rw [hDrec 1 (by norm_num)]
    norm_num [hD0]
  have hDpair : ∀ k, A047348.P8293776699486499960.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      A047348.P8293776699486499960.a (2 * k + 1) = 7 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
        refine ⟨by simp [hD0], by simpa using hD1⟩
    | succ k ih =>
        obtain ⟨ih0, ih1⟩ := ih
        have hfirst : A047348.P8293776699486499960.a (2 * (k + 1)) =
            7 * ((k + 1 : ℕ) : ℤ) + 2 := by
          have erec := hDrec (2 * (k + 1)) (by omega)
          have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [e1, ih1] at erec
          rw [erec]
          push_cast
          ring
        have hsecond : A047348.P8293776699486499960.a (2 * (k + 1) + 1) =
            7 * ((k + 1 : ℕ) : ℤ) + 4 := by
          have erec := hDrec (2 * (k + 1) + 1) (by omega)
          have e1 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
          rw [e1, hfirst] at erec
          rw [erec]
          push_cast
          ring
        exact ⟨hfirst, hsecond⟩
  have hf1 : ∀ j, P6839813331934522481.f1 j =
      A047348.P8293776699486499960.a j + 2 := by
    intro j
    simp [P6839813331934522481.f1, A047348]
  have hf_even : ∀ k, P6839813331934522481.f1 (2 * k) = 7 * (k : ℤ) + 4 := by
    intro k
    rw [hf1, (hDpair k).1]
    ring
  have hf_odd : ∀ k, P6839813331934522481.f1 (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    rw [hf1, (hDpair k).2]
    ring
  have hpchar : ∀ x : ℕ, (∀ j, P6839813331934522481.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
    intro x
    constructor
    · intro hp
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hne4 : x % 7 ≠ 4 := by
        intro h4
        apply hp (2 * (x / 7))
        rw [hf_even]
        have hxeq : x = 7 * (x / 7) + 4 := by omega
        exact_mod_cast hxeq.symm
      have hne6 : x % 7 ≠ 6 := by
        intro h6
        apply hp (2 * (x / 7) + 1)
        rw [hf_odd]
        have hxeq : x = 7 * (x / 7) + 6 := by omega
        exact_mod_cast hxeq.symm
      omega
    · intro hxmod j hEq
      have h46 : x % 7 = 4 ∨ x % 7 = 6 := by
        rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          have hj : j = 2 * k := by omega
          have hxeq : x = 7 * k + 4 := by
            rw [hj, hf_even] at hEq
            exact_mod_cast hEq.symm
          omega
        · right
          have hxeq : x = 7 * k + 6 := by
            rw [hk, hf_odd] at hEq
            exact_mod_cast hEq.symm
          omega
      rcases hxmod with h | h | h | h | h <;> omega
  have hBblock : ∀ q r, P12421009453321775014.a (5 * q + r) =
      7 * q + P12421009453321775014.a r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        have e : 5 * (q + 1) + r = (5 * q + r) + 5 := by ring
        rw [e, hBstep, ih]
        ring
  have hBspec : ∀ n, (P12421009453321775014.a n % 7 = 0 ∨
        P12421009453321775014.a n % 7 = 1 ∨ P12421009453321775014.a n % 7 = 2 ∨
        P12421009453321775014.a n % 7 = 3 ∨ P12421009453321775014.a n % 7 = 5) ∧
      ((P12421009453321775014.a (n + 1) = P12421009453321775014.a n + 1) ∨
        (P12421009453321775014.a (n + 1) = P12421009453321775014.a n + 2 ∧
          ((P12421009453321775014.a n + 1) % 7 = 4 ∨
            (P12421009453321775014.a n + 1) % 7 = 6))) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r :=
      ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have e1 : P12421009453321775014.a (5 * q + 0) = 7 * q := by
        simpa [hB0] using hBblock q 0
      have e2 : P12421009453321775014.a (5 * q + 0 + 1) = 7 * q + 1 := by
        have eidx : 5 * q + 0 + 1 = 5 * q + 1 := by ring
        rw [eidx]
        simpa [hB1] using hBblock q 1
      rw [e1, e2]
      refine ⟨by omega, by omega⟩
    · have e1 : P12421009453321775014.a (5 * q + 1) = 7 * q + 1 := by
        simpa [hB1] using hBblock q 1
      have e2 : P12421009453321775014.a (5 * q + 1 + 1) = 7 * q + 2 := by
        have eidx : 5 * q + 1 + 1 = 5 * q + 2 := by ring
        rw [eidx]
        simpa [hB2] using hBblock q 2
      rw [e1, e2]
      refine ⟨by omega, by omega⟩
    · have e1 : P12421009453321775014.a (5 * q + 2) = 7 * q + 2 := by
        simpa [hB2] using hBblock q 2
      have e2 : P12421009453321775014.a (5 * q + 2 + 1) = 7 * q + 3 := by
        have eidx : 5 * q + 2 + 1 = 5 * q + 3 := by ring
        rw [eidx]
        simpa [hB3] using hBblock q 3
      rw [e1, e2]
      refine ⟨by omega, by omega⟩
    · have e1 : P12421009453321775014.a (5 * q + 3) = 7 * q + 3 := by
        simpa [hB3] using hBblock q 3
      have e2 : P12421009453321775014.a (5 * q + 3 + 1) = 7 * q + 5 := by
        have eidx : 5 * q + 3 + 1 = 5 * q + 4 := by ring
        rw [eidx]
        simpa [hB4] using hBblock q 4
      rw [e1, e2]
      refine ⟨by omega, by omega⟩
    · have e1 : P12421009453321775014.a (5 * q + 4) = 7 * q + 5 := by
        simpa [hB4] using hBblock q 4
      have e2 : P12421009453321775014.a (5 * q + 4 + 1) = 7 * (q + 1) := by
        have eidx : 5 * q + 4 + 1 = 5 * (q + 1) + 0 := by ring
        rw [eidx]
        simpa [hB0] using hBblock (q + 1) 0
      rw [e1, e2]
      refine ⟨by omega, by omega⟩
  have hpB : ∀ n, ∀ j, P6839813331934522481.f1 j ≠
      ((P12421009453321775014.a n : ℕ) : ℤ) := by
    intro n
    exact (hpchar _).mpr (hBspec n).1
  have hcount : ∀ n, Nat.count
      (fun x : ℕ => ∀ j, P6839813331934522481.f1 j ≠ (x : ℤ))
      (P12421009453321775014.a n) = n := by
    intro n
    induction n with
    | zero => simp [hB0]
    | succ n ih =>
        have hpBn := hpB n
        rcases (hBspec n).2 with hnext | ⟨hnext, hmid⟩
        · rw [hnext, Nat.count_succ, if_pos hpBn, ih]
        · have hnp : ¬ ∀ j, P6839813331934522481.f1 j ≠
              ((P12421009453321775014.a n + 1 : ℕ) : ℤ) := by
            intro hp
            have hm := (hpchar _).mp hp
            omega
          rw [hnext]
          show Nat.count (fun x : ℕ => ∀ j, P6839813331934522481.f1 j ≠ (x : ℤ))
            ((P12421009453321775014.a n + 1) + 1) = n + 1
          rw [Nat.count_succ, if_neg hnp, Nat.count_succ, if_pos hpBn, ih]
  have hnth : ∀ n, Nat.nth
      (fun x : ℕ => ∀ j, P6839813331934522481.f1 j ≠ (x : ℤ)) n =
      P12421009453321775014.a n := by
    intro n
    have h : Nat.nth (fun x : ℕ => ∀ j, P6839813331934522481.f1 j ≠ (x : ℤ))
        (Nat.count (fun x : ℕ => ∀ j, P6839813331934522481.f1 j ≠ (x : ℤ))
          (P12421009453321775014.a n)) = P12421009453321775014.a n :=
      Nat.nth_count (hpB n)
    rw [hcount n] at h
    exact h
  intro n
  have hnn1 : n + 1 - 1 = n := by omega
  simp only [P6839813331934522481.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047373, hnn1, hnth n]

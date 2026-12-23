import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047348(n+1)-1]` -/
theorem A047316.P12095800669576237883.correct : A047316.P12095800669576237883.Spec := by
  classical
  set B := A047348.P8293776699486499960.a with hBdef
  set C := A047316.P10320612692205538692.a with hCdef
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hn0 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hn1 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 1 0 = 2 := rfl
  have hn2 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 2 0 = 2 := rfl
  have hn3 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hn4 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hn5 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hB0 : B 0 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [(2 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) 0 (by simp)
    simpa [hBdef, A047348.P8293776699486499960.a] using h
  have hBstep : ∀ k : ℕ, 1 ≤ k → B k = 7 * (k : ℤ) - 1 - B (k - 1) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ [(2 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) k (by simpa using hk)
    simp only [hBdef, A047348.P8293776699486499960.a]
    rw [h]
    have hkm : k - 1 < k := by omega
    simp only [hkm, if_true]
    push_cast
    ring
  have hB : ∀ m : ℕ, B (2 * m) = 7 * (m : ℤ) + 2 ∧ B (2 * m + 1) = 7 * (m : ℤ) + 4 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using hB0, ?_⟩
      have hstep := hBstep 1 (by omega)
      norm_num [hB0] at hstep ⊢
      linarith
    | succ m ih =>
      have heven : B (2 * (m + 1)) = 7 * ((m + 1 : ℕ) : ℤ) + 2 := by
        have hstep := hBstep (2 * (m + 1)) (by omega)
        have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [e, ih.2] at hstep
        push_cast at hstep ⊢
        linarith
      have hodd : B (2 * (m + 1) + 1) = 7 * ((m + 1 : ℕ) : ℤ) + 4 := by
        have hstep := hBstep (2 * (m + 1) + 1) (by omega)
        have e : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
        rw [e, heven] at hstep
        push_cast at hstep ⊢
        linarith
      exact ⟨heven, hodd⟩
  have hf1even : ∀ m : ℕ, P12095800669576237883.f1 (2 * m) = 7 * (m : ℤ) + 1 := by
    intro m
    have he : P12095800669576237883.f1 (2 * m) = B (2 * m) - 1 := by
      simp [P12095800669576237883.f1, A047348, ← hBdef]
    rw [he, (hB m).1]
    ring
  have hf1odd : ∀ m : ℕ, P12095800669576237883.f1 (2 * m + 1) = 7 * (m : ℤ) + 3 := by
    intro m
    have he : P12095800669576237883.f1 (2 * m + 1) = B (2 * m + 1) - 1 := by
      simp [P12095800669576237883.f1, A047348, ← hBdef]
    rw [he, (hB m).2]
    ring
  have hPiff : ∀ x : ℕ, (∀ j, P12095800669576237883.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · apply h (2 * (x / 7))
        rw [hf1even (x / 7)]
        omega
      · apply h (2 * (x / 7) + 1)
        rw [hf1odd (x / 7)]
        omega
    · intro h j hj
      have hcases : (∃ m, j = 2 * m) ∨ (∃ m, j = 2 * m + 1) := by
        rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m, by omega⟩
        · exact Or.inr ⟨m, by omega⟩
      rcases hcases with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [hf1even m] at hj
        have hx : x % 7 = 1 := by omega
        exact h.1 hx
      · rw [hf1odd m] at hj
        have hx : x % 7 = 3 := by omega
        exact h.2 hx
  have hCeq : ∀ n : ℕ, C n = SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [hCdef, A047316.P10320612692205538692.a]
  have hC0 : C 0 = 0 := by
    rw [hCeq 0, SequenceMachineLib.ogf_zero, hn0]
  have hC1 : C 1 = 2 := by
    rw [hCeq 1, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hCeq, hC0, hn1, hd1]
  have hC2 : C 2 = 4 := by
    rw [hCeq 2, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hCeq, hC0, hC1, hn2, hd1, hd2]
  have hC3 : C 3 = 5 := by
    rw [hCeq 3, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hCeq, hC0, hC1, hC2, hn3, hd1, hd2, hd3]
  have hC4 : C 4 = 6 := by
    rw [hCeq 4, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hCeq, hC0, hC1, hC2, hC3, hn4, hd1, hd2, hd3, hd4]
  have hC5 : C 5 = 7 := by
    rw [hCeq 5, SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ← hCeq, hC0, hC1, hC2, hC3, hC4, hn5, hd1, hd2, hd3, hd4, hd5]
  have hClag : ∀ n : ℕ, 6 ≤ n → C n = C (n - 1) + C (n - 5) - C (n - 6) := by
    intro n hn
    have hnumlen : ([0, 2, 2, 1, 1, 1] : List ℤ).length ≤ n := by simpa using hn
    have hdenlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by simp; omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hnumlen hdenlen
    simp only [← hCeq] at h
    simp [Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] at h
    linarith
  have hCshift : ∀ k : ℕ, C (k + 5) = C k + 7 := by
    intro k
    induction k with
    | zero => simp [hC5, hC0]
    | succ k ih =>
      have hlag := hClag (k + 6) (by omega)
      have e1 : k + 6 - 1 = k + 5 := by omega
      have e5 : k + 6 - 5 = k + 1 := by omega
      have e6 : k + 6 - 6 = k := by omega
      rw [e1, e5, e6] at hlag
      have eg : k + 1 + 5 = k + 6 := by omega
      rw [eg]
      linarith
  have hCblock : ∀ q r : ℕ, C (5 * q + r) = C r + 7 * (q : ℤ) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have e : 5 * (q + 1) + r = (5 * q + r) + 5 := by ring
      rw [e, hCshift (5 * q + r), ih r]
      push_cast
      ring
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P12095800669576237883.f1 j ≠ (x : ℤ)) m = m - ((m + 5) / 7 + (m + 3) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P12095800669576237883.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm7 := (hPiff m).mp hm
        omega
      · rw [if_neg hm]
        have hm7 : m % 7 = 1 ∨ m % 7 = 3 := by
          by_contra hc
          apply hm
          apply (hPiff m).mpr
          omega
        omega
  have hinf : {x : ℕ | ∀ j, P12095800669576237883.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    exact (hPiff _).mpr ⟨by omega, by omega⟩
  intro n
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hc := Nat.count_nth_of_infinite hinf n
  rw [hcount] at hc
  have hmem7 := (hPiff _).mp hmem
  obtain ⟨hm1, hm3⟩ := hmem7
  have hr7 : ∀ m : ℕ, m % 7 ≠ 1 → m % 7 ≠ 3 →
      m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
    intro m h1 h3
    omega
  have hr := hr7 _ hm1 hm3
  simp only [P12095800669576237883.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, A047316, ← hCdef]
  have en : n + 1 - 1 = n := by omega
  rw [en]
  have hblock : C n = C (n % 5) + 7 * ((n / 5 : ℕ) : ℤ) := by
    have h := hCblock (n / 5) (n % 5)
    have e : 5 * (n / 5) + n % 5 = n := by omega
    rw [e] at h
    exact h
  have hn5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr|hr|hr|hr|hr <;> rcases hn5 with h5|h5|h5|h5|h5 <;> rw [h5] at hblock <;> simp only [hC0, hC1, hC2, hC3, hC4] at hblock <;> omega

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, ∑[n]+1)]+n` -/
theorem A047255.P11458154762327143968.correct : A047255.P11458154762327143968.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047255 m = (A047255.P1071511240433996966.a (m - 1) : ℤ) := by
    intro m
    simp only [A047255]
  rw [hA (n + 1)]
  simp only [Nat.add_sub_cancel]
  have hf_eq : ∀ n : ℕ, P11458154762327143968.f1 n =
      Nat.land 1 ((∑ j ∈ Finset.range (n + 1), j) + 1) := by
    intro n
    simp only [P11458154762327143968.f1, P11458154762327143968.f2,
      SequenceMachineLib.memo_apply]
  have ha_eq : ∀ n : ℕ, P11458154762327143968.a n =
      (∑ j ∈ Finset.range (n + 1), P11458154762327143968.f1 j) + n := by
    intro n
    simp only [P11458154762327143968.a, SequenceMachineLib.memo_apply]
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    first
    | omega
    | simp
  have hf_period : ∀ n : ℕ,
      P11458154762327143968.f1 (n + 4) = P11458154762327143968.f1 n := by
    intro n
    have hsum : (∑ j ∈ Finset.range (n + 4 + 1), j) =
        (∑ j ∈ Finset.range (n + 1), j) + (n + 1) + (n + 2) + (n + 3) + (n + 4) := by
      simp only [Finset.sum_range_succ]
    rw [hf_eq (n + 4), hf_eq n, hsum, hland, hland]
    omega
  have hf_period_q : ∀ q t : ℕ,
      P11458154762327143968.f1 (t + 4 * q) = P11458154762327143968.f1 t := by
    intro q
    induction q with
    | zero =>
      intro t
      simp
    | succ q ih =>
      intro t
      have e : t + 4 * (q + 1) = (t + 4 * q) + 4 := by ring
      rw [e, hf_period, ih]
  have hf0 : P11458154762327143968.f1 0 = 1 := by decide
  have hf1 : P11458154762327143968.f1 1 = 0 := by decide
  have hf2 : P11458154762327143968.f1 2 = 0 := by decide
  have hf3 : P11458154762327143968.f1 3 = 1 := by decide
  have hf4 : P11458154762327143968.f1 4 = 1 := by decide
  have hf5 : P11458154762327143968.f1 5 = 0 := by decide
  have hf6 : P11458154762327143968.f1 6 = 0 := by decide
  have hfour : ∀ t : ℕ, P11458154762327143968.f1 t +
      P11458154762327143968.f1 (t + 1) + P11458154762327143968.f1 (t + 2) +
      P11458154762327143968.f1 (t + 3) = 2 := by
    intro t
    obtain ⟨q, r, ht, hr⟩ : ∃ q r, t = 4 * q + r ∧ r < 4 := by
      refine ⟨t / 4, t % 4, ?_, Nat.mod_lt t (by norm_num)⟩
      have hmod := Nat.mod_add_div t 4
      omega
    subst ht
    have g0 : P11458154762327143968.f1 (4 * q + r) =
        P11458154762327143968.f1 r := by
      have e : 4 * q + r = r + 4 * q := by ring
      rw [e, hf_period_q]
    have g1 : P11458154762327143968.f1 (4 * q + r + 1) =
        P11458154762327143968.f1 (r + 1) := by
      have e : 4 * q + r + 1 = (r + 1) + 4 * q := by ring
      rw [e, hf_period_q]
    have g2 : P11458154762327143968.f1 (4 * q + r + 2) =
        P11458154762327143968.f1 (r + 2) := by
      have e : 4 * q + r + 2 = (r + 2) + 4 * q := by ring
      rw [e, hf_period_q]
    have g3 : P11458154762327143968.f1 (4 * q + r + 3) =
        P11458154762327143968.f1 (r + 3) := by
      have e : 4 * q + r + 3 = (r + 3) + 4 * q := by ring
      rw [e, hf_period_q]
    rw [g0, g1, g2, g3]
    interval_cases r <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, hf6]
  have ha0 : P11458154762327143968.a 0 = 1 := by decide
  have ha1 : P11458154762327143968.a 1 = 2 := by decide
  have ha2 : P11458154762327143968.a 2 = 3 := by decide
  have ha3 : P11458154762327143968.a 3 = 5 := by decide
  have hb0 : A047255.P1071511240433996966.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047255.P1071511240433996966.a] using h
  have hb1 : A047255.P1071511240433996966.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047255.P1071511240433996966.a] using h
  have hb2 : A047255.P1071511240433996966.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047255.P1071511240433996966.a] using h
  have hb3 : A047255.P1071511240433996966.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047255.P1071511240433996966.a] using h
  have hb_all : ∀ n : ℕ, 4 ≤ n ->
      A047255.P1071511240433996966.a n =
        A047255.P1071511240433996966.a (n - 4) + 6 := by
    intro n hn
    have hlen : ([1, 2, 3, 5] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) hlen
    have hlt : n - 4 < n := by omega
    simpa [A047255.P1071511240433996966.a, hlt] using h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · rw [ha0, hb0]
      · rw [ha1, hb1]
      · rw [ha2, hb2]
      · rw [ha3, hb3]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ih' := ih m (by omega)
      have hb_eq : A047255.P1071511240433996966.a (m + 4) =
          A047255.P1071511240433996966.a m + 6 := by
        have h := hb_all (m + 4) (by omega)
        simpa using h
      have hsplit : (∑ j ∈ Finset.range (m + 4 + 1), P11458154762327143968.f1 j) =
          (∑ j ∈ Finset.range (m + 1), P11458154762327143968.f1 j) +
            (P11458154762327143968.f1 (m + 1) + P11458154762327143968.f1 (m + 1 + 1) +
              P11458154762327143968.f1 (m + 1 + 2) +
              P11458154762327143968.f1 (m + 1 + 3)) := by
        simp only [Finset.sum_range_succ]
        ring
      have ha_step : P11458154762327143968.a (m + 4) =
          P11458154762327143968.a m + 6 := by
        rw [ha_eq (m + 4), ha_eq m, hsplit, hfour (m + 1)]
        ring
      rw [ha_step, hb_eq]
      push_cast
      rw [ih']

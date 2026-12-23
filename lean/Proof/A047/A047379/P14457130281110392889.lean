import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047379.P14457130281110392889.correct : A047379.P14457130281110392889.Spec := by
  have hf0 : P14457130281110392889.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 0) (by decide)
    simpa [P14457130281110392889.f1] using h
  have hf1 : P14457130281110392889.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 1) (by decide)
    simpa [P14457130281110392889.f1] using h
  have hf2 : P14457130281110392889.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 2) (by decide)
    simpa [P14457130281110392889.f1] using h
  have hf3 : P14457130281110392889.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 3) (by decide)
    simpa [P14457130281110392889.f1] using h
  have hf4 : P14457130281110392889.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := 4) (by decide)
    simpa [P14457130281110392889.f1] using h
  have hf_rec : ∀ n, 5 ≤ n →
      P14457130281110392889.f1 n = Nat.factorial (P14457130281110392889.f1 (n - 4)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [0, 2, 2, 1, 2]
      (fun n f1 => Nat.factorial (f1 (n - 4))) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [P14457130281110392889.f1, hlt] using h
  have hper : ∀ k, P14457130281110392889.f1 (4 * k + 1) = 2 ∧
      P14457130281110392889.f1 (4 * k + 2) = 2 ∧
      P14457130281110392889.f1 (4 * k + 3) = 1 ∧
      P14457130281110392889.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hf1
      · simpa using hf2
      · simpa using hf3
      · simpa using hf4
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hrec := hf_rec (4 * (k + 1) + 1) (by omega)
        have e : 4 * (k + 1) + 1 - 4 = 4 * k + 1 := by omega
        rw [e, h1] at hrec
        have hfact : Nat.factorial 2 = 2 := rfl
        rw [hfact] at hrec
        exact hrec
      · have hrec := hf_rec (4 * (k + 1) + 2) (by omega)
        have e : 4 * (k + 1) + 2 - 4 = 4 * k + 2 := by omega
        rw [e, h2] at hrec
        have hfact : Nat.factorial 2 = 2 := rfl
        rw [hfact] at hrec
        exact hrec
      · have hrec := hf_rec (4 * (k + 1) + 3) (by omega)
        have e : 4 * (k + 1) + 3 - 4 = 4 * k + 3 := by omega
        rw [e, h3] at hrec
        have hfact : Nat.factorial 1 = 1 := rfl
        rw [hfact] at hrec
        exact hrec
      · have hrec := hf_rec (4 * (k + 1) + 4) (by omega)
        have e : 4 * (k + 1) + 4 - 4 = 4 * k + 4 := by omega
        rw [e, h4] at hrec
        have hfact : Nat.factorial 2 = 2 := rfl
        rw [hfact] at hrec
        exact hrec
  have hblock : ∀ m, P14457130281110392889.f1 (m + 1) +
      P14457130281110392889.f1 (m + 2) +
      P14457130281110392889.f1 (m + 3) +
      P14457130281110392889.f1 (m + 4) = 7 := by
    intro m
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have e1 : m + 1 = 4 * (m / 4) + 1 := by omega
      have e2 : m + 2 = 4 * (m / 4) + 2 := by omega
      have e3 : m + 3 = 4 * (m / 4) + 3 := by omega
      have e4 : m + 4 = 4 * (m / 4) + 4 := by omega
      rw [e1, e2, e3, e4, (hper (m / 4)).1, (hper (m / 4)).2.1,
        (hper (m / 4)).2.2.1, (hper (m / 4)).2.2.2]
    · have e1 : m + 1 = 4 * (m / 4) + 2 := by omega
      have e2 : m + 2 = 4 * (m / 4) + 3 := by omega
      have e3 : m + 3 = 4 * (m / 4) + 4 := by omega
      have e4 : m + 4 = 4 * (m / 4 + 1) + 1 := by omega
      rw [e1, e2, e3, e4, (hper (m / 4)).2.1, (hper (m / 4)).2.2.1,
        (hper (m / 4)).2.2.2, (hper (m / 4 + 1)).1]
    · have e1 : m + 1 = 4 * (m / 4) + 3 := by omega
      have e2 : m + 2 = 4 * (m / 4) + 4 := by omega
      have e3 : m + 3 = 4 * (m / 4 + 1) + 1 := by omega
      have e4 : m + 4 = 4 * (m / 4 + 1) + 2 := by omega
      rw [e1, e2, e3, e4, (hper (m / 4)).2.2.1, (hper (m / 4)).2.2.2,
        (hper (m / 4 + 1)).1, (hper (m / 4 + 1)).2.1]
    · have e1 : m + 1 = 4 * (m / 4) + 4 := by omega
      have e2 : m + 2 = 4 * (m / 4 + 1) + 1 := by omega
      have e3 : m + 3 = 4 * (m / 4 + 1) + 2 := by omega
      have e4 : m + 4 = 4 * (m / 4 + 1) + 3 := by omega
      rw [e1, e2, e3, e4, (hper (m / 4)).2.2.2, (hper (m / 4 + 1)).1,
        (hper (m / 4 + 1)).2.1, (hper (m / 4 + 1)).2.2.1]
  have ha_eq : ∀ n, P14457130281110392889.a n =
      ∑ j ∈ Finset.range (n + 1), P14457130281110392889.f1 j := by
    intro n
    simp [P14457130281110392889.a]
  have ha0 : P14457130281110392889.a 0 = 0 := by
    norm_num [P14457130281110392889.a, hf0]
  have ha1 : P14457130281110392889.a 1 = 2 := by
    norm_num [P14457130281110392889.a, hf0, hf1, Finset.sum_range_succ]
  have ha2 : P14457130281110392889.a 2 = 4 := by
    norm_num [P14457130281110392889.a, hf0, hf1, hf2, Finset.sum_range_succ]
  have ha3 : P14457130281110392889.a 3 = 5 := by
    norm_num [P14457130281110392889.a, hf0, hf1, hf2, hf3, Finset.sum_range_succ]
  have ha_rec : ∀ m, P14457130281110392889.a (m + 4) =
      P14457130281110392889.a m + 7 := by
    intro m
    rw [ha_eq (m + 4), ha_eq m]
    have hsum : (∑ j ∈ Finset.range (m + 4 + 1), P14457130281110392889.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P14457130281110392889.f1 j) + 7 := by
      have hb := hblock m
      simp only [Finset.sum_range_succ]
      omega
    exact hsum
  have hB_expr : ∀ n, A047379 (n + 1) =
      ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ := by
    intro n
    simp [A047379, A047379.P17549480005259058231.a]
  have hB0 : A047379 (0 + 1) = 0 := by
    rw [hB_expr 0]
    norm_num
  have hB1 : A047379 (1 + 1) = 2 := by
    rw [hB_expr 1]
    norm_num
  have hB2 : A047379 (2 + 1) = 4 := by
    rw [hB_expr 2]
    norm_num
  have hB3 : A047379 (3 + 1) = 5 := by
    rw [hB_expr 3]
    norm_num
  have hB_rec : ∀ m, A047379 (m + 4 + 1) =
      A047379 (m + 1) + 7 := by
    intro m
    rw [hB_expr (m + 4), hB_expr m, ← Int.floor_add_intCast]
    congr 1
    push_cast
    ring
  have key : ∀ n, (P14457130281110392889.a n : ℤ) =
      A047379 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 4 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        rw [ha_rec m, hB_rec m]
        push_cast
        rw [ih m (by omega)]
      · interval_cases n
        · rw [ha0, hB0]
          norm_num
        · rw [ha1, hB1]
          norm_num
        · rw [ha2, hB2]
          norm_num
        · rw [ha3, hB3]
          norm_num
  intro n
  exact key n

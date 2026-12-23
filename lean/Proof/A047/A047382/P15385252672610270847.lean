import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[6-gcd(2, n)²]-2` -/
theorem A047382.P15385252672610270847.correct : A047382.P15385252672610270847.Spec := by
  have hgcd : ∀ j : ℕ, Nat.gcd 2 j = if j % 2 = 0 then 2 else 1 := by
    intro j
    by_cases hj : j % 2 = 0
    · rw [if_pos hj]
      exact Nat.dvd_antisymm (Nat.gcd_dvd_left 2 j)
        (Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero hj))
    · rw [if_neg hj]
      have hne : Nat.gcd 2 j ≠ 0 := by
        intro h0
        have hd := Nat.gcd_dvd_left 2 j
        rw [h0] at hd
        simp at hd
      have hpos : 0 < Nat.gcd 2 j := by omega
      have hle : Nat.gcd 2 j ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 j)
      have h12 : Nat.gcd 2 j = 1 ∨ Nat.gcd 2 j = 2 := by omega
      rcases h12 with h1 | h2
      · exact h1
      · exfalso
        have hdvd : Nat.gcd 2 j ∣ j := Nat.gcd_dvd_right 2 j
        rw [h2] at hdvd
        apply hj
        omega
  have hf : ∀ j : ℕ, P15385252672610270847.f1 j =
      if j % 2 = 0 then 2 else 5 := by
    intro j
    by_cases hj : j % 2 = 0 <;> simp [P15385252672610270847.f1, hgcd j, hj]
  have hpair : ∀ n : ℕ, P15385252672610270847.f1 n +
      P15385252672610270847.f1 (n + 1) = 7 := by
    intro n
    rw [hf n, hf (n + 1)]
    by_cases hn : n % 2 = 0
    · have h1 : ¬ (n + 1) % 2 = 0 := by omega
      rw [if_pos hn, if_neg h1]
      norm_num
    · have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos h1]
      norm_num
  have hf0 : P15385252672610270847.f1 0 = 2 := by simp [hf 0]
  have hA0 : P15385252672610270847.a 0 = 0 := by
    simp [P15385252672610270847.a, hf0]
  have hB0 : A047382.P7666088455482329540.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([(0 : ℤ)]).length := by simp
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) hlt
    simpa [A047382.P7666088455482329540.a] using h
  have hAsucc : ∀ n : ℕ, P15385252672610270847.a (n + 1) =
      P15385252672610270847.a n + P15385252672610270847.f1 (n + 1) := by
    intro n
    simp only [P15385252672610270847.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    ring
  have hBsucc : ∀ n : ℕ, A047382.P7666088455482329540.a (n + 1) =
      7 * ((n : ℤ) + 1 + 1) - A047382.P7666088455482329540.a n - 9 := by
    intro n
    have hlen : ([(0 : ℤ)]).length ≤ n + 1 := by simp
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) hlen
    simpa [A047382.P7666088455482329540.a] using h
  have key : ∀ n : ℕ, P15385252672610270847.a n =
      A047382.P7666088455482329540.a n ∧
      (n = 0 ∨ P15385252672610270847.a n + P15385252672610270847.a (n - 1) =
        7 * (n : ℤ) - 2) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hA0, hB0]
      · left; rfl
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have ha1 : P15385252672610270847.a 1 =
            P15385252672610270847.a 0 + P15385252672610270847.f1 1 :=
          hAsucc 0
        have hb1 : A047382.P7666088455482329540.a 1 =
            7 * (((0 : ℕ) : ℤ) + 1 + 1) -
              A047382.P7666088455482329540.a 0 - 9 :=
          hBsucc 0
        have hf1v : P15385252672610270847.f1 1 = 5 := by simp [hf 1]
        constructor
        · show P15385252672610270847.a 1 =
            A047382.P7666088455482329540.a 1
          rw [ha1, hb1, hA0, hB0, hf1v]
          norm_num
        · right
          show P15385252672610270847.a 1 + P15385252672610270847.a 0 =
            7 * ((1 : ℕ) : ℤ) - 2
          rw [ha1, hA0, hf1v]
          norm_num
      · have ih2 := ih.2.resolve_left hn0
        have hAn : P15385252672610270847.a n =
            P15385252672610270847.a (n - 1) + P15385252672610270847.f1 n := by
          have h := hAsucc (n - 1)
          have hnn : n - 1 + 1 = n := by omega
          rw [hnn] at h
          exact h
        constructor
        · linarith [hAsucc n, hBsucc n, ih.1, ih2, hAn, hpair n]
        · right
          rw [Nat.add_sub_cancel]
          push_cast
          linarith [hAsucc n, ih2, hAn, hpair n]
  intro n
  have htarget : A047382 (n + 1) =
      A047382.P7666088455482329540.a n := by
    simp [A047382]
  rw [htarget]
  exact (key n).1

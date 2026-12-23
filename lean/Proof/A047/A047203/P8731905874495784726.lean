import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, ∑[∑[n]])]+n` -/
theorem A047203.P8731905874495784726.correct : A047203.P8731905874495784726.Spec := by
  unfold P8731905874495784726.Spec
  have hf3 : ∀ j, P8731905874495784726.f3 j = j := by
    intro j
    simp [P8731905874495784726.f3]
  have hf2succ : ∀ m, P8731905874495784726.f2 (m + 1) = P8731905874495784726.f2 m + (m + 1) := by
    intro m
    simp [P8731905874495784726.f2, hf3, Finset.sum_range_succ]
  have hpar : ∀ n,
      P8731905874495784726.f2 n % 2 = (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) ∧
      (∑ j ∈ Finset.range (n + 1), P8731905874495784726.f2 j) % 2 =
        (if n % 4 = 1 then 1 else 0) := by
    intro n
    induction n with
    | zero => simp [P8731905874495784726.f2, hf3]
    | succ n ih =>
      obtain ⟨ih2, ihS⟩ := ih
      have hfn : P8731905874495784726.f2 (n + 1) =
          P8731905874495784726.f2 n + (n + 1) := hf2succ n
      have hSn : (∑ j ∈ Finset.range (n + 1 + 1), P8731905874495784726.f2 j) =
          (∑ j ∈ Finset.range (n + 1), P8731905874495784726.f2 j) +
            P8731905874495784726.f2 (n + 1) := Finset.sum_range_succ _ _
      have hcase : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hcase with h | h | h | h <;> split_ifs at ih2 ihS ⊢ <;> omega
  have hland : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    first
      | exact (Nat.land_comm 1 x).trans (Nat.and_one x)
      | omega
      | simp
  have hf1char : ∀ n, P8731905874495784726.f1 n =
      (if n % 4 = 1 then 1 else 0) := by
    intro n
    have h1 : P8731905874495784726.f1 n =
        Nat.land 1 (∑ j ∈ Finset.range (n + 1), P8731905874495784726.f2 j) := by
      simp [P8731905874495784726.f1]
    rw [h1, hland]
    exact (hpar n).2
  have ha_eq : ∀ m, P8731905874495784726.a m =
      (∑ j ∈ Finset.range (m + 1), P8731905874495784726.f1 j) + m := by
    intro m
    simp [P8731905874495784726.a]
  have ha_succ : ∀ k, (P8731905874495784726.a (k + 1) : ℤ) =
      (P8731905874495784726.a k : ℤ) + (P8731905874495784726.f1 (k + 1) : ℤ) + 1 := by
    intro k
    rw [ha_eq (k + 1), ha_eq k, Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P8731905874495784726.a 0 = 0 := by decide
  have ha1 : P8731905874495784726.a 1 = 2 := by decide
  have ha2 : P8731905874495784726.a 2 = 3 := by decide
  have ha3 : P8731905874495784726.a 3 = 4 := by decide
  have ha4 : P8731905874495784726.a 4 = 5 := by decide
  have hB0 : A047203.P9378854928714187791.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [A047203.P9378854928714187791.a] using h
  have hB1 : A047203.P9378854928714187791.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [A047203.P9378854928714187791.a] using h
  have hB2 : A047203.P9378854928714187791.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [A047203.P9378854928714187791.a] using h
  have hB3 : A047203.P9378854928714187791.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [A047203.P9378854928714187791.a] using h
  have hB4 : A047203.P9378854928714187791.a 4 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [A047203.P9378854928714187791.a] using h
  have hBrec : ∀ k, 5 ≤ k →
      A047203.P9378854928714187791.a k =
        A047203.P9378854928714187791.a (k - 1) +
          A047203.P9378854928714187791.a (k - 4) -
            A047203.P9378854928714187791.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simp; omega)
    dsimp only at h
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
      if_pos (show k - 5 < k by omega)] at h
    exact h
  have key : ∀ n, (P8731905874495784726.a n : ℤ) =
      A047203.P9378854928714187791.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, hB0, hB1, hB2, hB3, hB4]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        have hB := hBrec (m + 5) (by omega)
        rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
          show m + 5 - 5 = m by omega] at hB
        rw [hB, ← ih (m + 4) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega)]
        have e1 := ha_succ (m + 4)
        have e2 := ha_succ m
        rw [show m + 4 + 1 = m + 5 by omega] at e1
        have ef : P8731905874495784726.f1 (m + 5) = P8731905874495784726.f1 (m + 1) := by
          have hmod : (m + 5) % 4 = (m + 1) % 4 := by omega
          rw [hf1char (m + 5), hf1char (m + 1), hmod]
        rw [ef] at e1
        omega
  intro n
  have hR : A047203 (n + 1) = A047203.P9378854928714187791.a n := by
    simp [A047203]
  rw [hR]
  exact key n

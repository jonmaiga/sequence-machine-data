import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²]-1` -/
theorem A047204.P9685075898767516946.correct : A047204.P9685075898767516946.Spec := by
  have hf_even : ∀ k : ℕ, P9685075898767516946.f1 (2 * k) = 4 := by
    intro k
    have hg : Nat.gcd 2 (2 * k) = 2 := by
      calc Nat.gcd 2 (2 * k) = Nat.gcd ((2 * k) % 2) 2 := by rw [Nat.gcd_rec]
        _ = 2 := by rw [show (2 * k) % 2 = 0 by omega]; simp
    simp [P9685075898767516946.f1, hg]
  have hf_odd : ∀ k : ℕ, P9685075898767516946.f1 (2 * k + 1) = 1 := by
    intro k
    have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
      calc Nat.gcd 2 (2 * k + 1) = Nat.gcd ((2 * k + 1) % 2) 2 := by rw [Nat.gcd_rec]
        _ = 1 := by rw [show (2 * k + 1) % 2 = 1 by omega]; simp
    simp [P9685075898767516946.f1, hg]
  have hSpair : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k + 1), P9685075898767516946.f1 j) = 5 * k + 4 ∧
      (∑ j ∈ Finset.range (2 * k + 2), P9685075898767516946.f1 j) = 5 * k + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hf_even 0]
      · simp [Finset.sum_range_succ, hf_even 0, hf_odd 0]
    | succ k ih =>
      obtain ⟨ihE, ihO⟩ := ih
      have hfe : P9685075898767516946.f1 (2 * k + 2) = 4 := by
        have h := hf_even (k + 1)
        rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
      have heven : (∑ j ∈ Finset.range (2 * (k + 1) + 1), P9685075898767516946.f1 j) =
          5 * (k + 1) + 4 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ihO, hfe]
        ring
      have hodd : (∑ j ∈ Finset.range (2 * (k + 1) + 2), P9685075898767516946.f1 j) =
          5 * (k + 1) + 5 := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, Finset.sum_range_succ, heven,
          hf_odd (k + 1)]
      exact ⟨heven, hodd⟩
  have hB0 : A047204.P10850442423767892952.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := 0) (by simp)
    simpa [A047204.P10850442423767892952.a] using h
  have hBrec : ∀ n : ℕ, 1 ≤ n →
      A047204.P10850442423767892952.a n =
        (5 * ((n : ℤ) + 1)) - A047204.P10850442423767892952.a (n - 1) - 3 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [3]
      (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 3) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [A047204.P10850442423767892952.a, hlt] using h
  have hBpair : ∀ k : ℕ,
      A047204.P10850442423767892952.a (2 * k) = 5 * (k : ℤ) + 3 ∧
      A047204.P10850442423767892952.a (2 * k + 1) = 5 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h1 := hBrec 1 (by norm_num)
        rw [show (1 : ℕ) - 1 = 0 by norm_num, hB0] at h1
        norm_num at h1
        norm_num
        exact h1
    | succ k ih =>
      obtain ⟨ihE, ihO⟩ := ih
      have heven : A047204.P10850442423767892952.a (2 * (k + 1)) =
          5 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hBrec (2 * (k + 1)) (by omega)
        have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [e, ihO] at h
        push_cast at h ⊢
        linarith
      have hodd : A047204.P10850442423767892952.a (2 * (k + 1) + 1) =
          5 * ((k + 1 : ℕ) : ℤ) + 4 := by
        have h := hBrec (2 * (k + 1) + 1) (by omega)
        have e : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
        rw [e, heven] at h
        push_cast at h ⊢
        linarith
      exact ⟨heven, hodd⟩
  intro n
  have hA : A047204 (n + 1) =
      A047204.P10850442423767892952.a n := by
    simp [A047204]
  rw [hA]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn]
    obtain ⟨hBe, _hBo⟩ := hBpair k
    obtain ⟨hSe, _hSo⟩ := hSpair k
    rw [hBe]
    simp only [P9685075898767516946.a, SequenceMachineLib.memo_apply, hSe]
    push_cast
    ring
  · rw [hk]
    obtain ⟨_hBe, hBo⟩ := hBpair k
    obtain ⟨_hSe, hSo⟩ := hSpair k
    rw [hBo]
    simp only [P9685075898767516946.a, SequenceMachineLib.memo_apply]
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, hSo]
    push_cast
    ring

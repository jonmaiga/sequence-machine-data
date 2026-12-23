import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(2-A047358(n+1))` -/
theorem A047274.P9232264260124126150.correct : A047274.P9232264260124126150.Spec := by
  intro n
  have hX0 : A047274.P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by simp)
    simpa [A047274.P7752692210425031981.a] using h
  have hY0 : A047358.P8198623027972847726.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := 0) (by simp)
    simpa [A047358.P8198623027972847726.a] using h
  have hXrec : ∀ n : ℕ, 1 ≤ n →
      A047274.P7752692210425031981.a n =
        (7 * (n + 1) : ℤ) - A047274.P7752692210425031981.a (n - 1) - 13 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [A047274.P7752692210425031981.a, hlt] using h
  have hYrec : ∀ n : ℕ, 1 ≤ n →
      A047358.P8198623027972847726.a n =
        (7 * (n + 1) : ℤ) - A047358.P8198623027972847726.a (n - 1) - 9 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 9) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [A047358.P8198623027972847726.a, hlt] using h
  have hX1 : A047274.P7752692210425031981.a 1 = 1 := by
    rw [hXrec 1 (by norm_num), show (1 : ℕ) - 1 = 0 by norm_num, hX0]
    norm_num
  have hY1 : A047358.P8198623027972847726.a 1 = 3 := by
    rw [hYrec 1 (by norm_num), show (1 : ℕ) - 1 = 0 by norm_num, hY0]
    norm_num
  have key : ∀ k : ℕ,
      A047274.P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
      A047274.P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 ∧
      A047358.P8198623027972847726.a (2 * k) = 7 * (k : ℤ) + 2 ∧
      A047358.P8198623027972847726.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hX0, hX1, hY0, hY1]
    | succ k ih =>
      obtain ⟨ihXe, ihXo, ihYe, ihYo⟩ := ih
      have eX : A047274.P7752692210425031981.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        have h := hXrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ihXo] at h
        rw [h]
        push_cast
        ring
      have eXo : A047274.P7752692210425031981.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hXrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, eX] at h
        rw [h]
        push_cast
        ring
      have eY : A047358.P8198623027972847726.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 2 := by
        have h := hYrec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ihYo] at h
        rw [h]
        push_cast
        ring
      have eYo : A047358.P8198623027972847726.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hYrec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, eY] at h
        rw [h]
        push_cast
        ring
      exact ⟨eX, eXo, eY, eYo⟩
  simp only [A047274.P9232264260124126150.a, SequenceMachineLib.memo_apply,
    A047358, A047274, Nat.add_sub_cancel]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
    refine ⟨n / 2, ?_⟩
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt n (show 0 < 2 by norm_num)
      omega
    have hdiv := Nat.div_add_mod n 2
    rcases hmod with h0 | h1
    · left
      omega
    · right
      omega
  · obtain ⟨ihXe, _, ihYe, _⟩ := key k
    have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    have hle : (2 : ℤ) - (7 * (k : ℤ) + 2) ≤ 0 := by omega
    rw [ihYe, ihXe, abs_of_nonpos hle]
    ring
  · obtain ⟨_, ihXo, _, ihYo⟩ := key k
    have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    have hle : (2 : ℤ) - (7 * (k : ℤ) + 3) ≤ 0 := by omega
    rw [ihYo, ihXo, abs_of_nonpos hle]
    ring

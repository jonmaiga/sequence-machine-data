import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((2*n+1)/5)+C(n+1, n)` -/
theorem A047317.P14027925999853064523.correct : A047317.P14027925999853064523.Spec := by
  intro n
  have hchoose : ∀ k : ℕ, Nat.choose (k + 1) k = k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.choose_succ_succ (k + 1) k, ih, Nat.choose_self]
  have hf : ∀ k : ℕ, P14027925999853064523.a k = ⌊(2 * (k : ℚ) + 1) / 5⌋ + ((k : ℤ) + 1) := by
    intro k
    show ⌊(2 * (k : ℚ) + 1) / 5⌋ + (Nat.choose (k + 1) k : ℤ) = ⌊(2 * (k : ℚ) + 1) / 5⌋ + ((k : ℤ) + 1)
    rw [hchoose k]
    push_cast
    ring
  have hb0 : P6404990749782166978.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 0 = 1
    simpa using h
  have hb1 : P6404990749782166978.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 1 = 2
    simpa using h
  have hb2 : P6404990749782166978.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 2 = 4
    simpa using h
  have hb3 : P6404990749782166978.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 3 = 5
    simpa using h
  have hb4 : P6404990749782166978.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 4 = 6
    simpa using h
  have hb5 : P6404990749782166978.a 5 = 8 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by simp)
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) 5 = 8
    simpa using h
  have hrec : ∀ m : ℕ, 6 ≤ m → P6404990749782166978.a m = P6404990749782166978.a (m - 1) + P6404990749782166978.a (m - 5) - P6404990749782166978.a (m - 6) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := m) (by simpa using hm)
    have h1 : m - 1 < m := by omega
    have h5 : m - 5 < m := by omega
    have h6 : m - 6 < m := by omega
    show SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) m = SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (m - 1) + SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (m - 5) - SequenceMachineLib.rec [(1 : ℤ), 2, 4, 5, 6, 8] (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (m - 6)
    rw [h]
    simp [h1, h5, h6]
  have key : ∀ N n : ℕ, n < N → P14027925999853064523.a n = P6404990749782166978.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N ih =>
      intro n hn
      by_cases hn6 : n < 6
      · interval_cases n <;> norm_num [hf, hb0, hb1, hb2, hb3, hb4, hb5]
      · have hn6' : 6 ≤ n := by omega
        obtain ⟨a, rfl⟩ : ∃ a, n = a + 6 := ⟨n - 6, by omega⟩
        have ih1 := ih (a + 5) (by omega)
        have ih5 := ih (a + 1) (by omega)
        have ih6 := ih a (by omega)
        have hrec' := hrec (a + 6) (by omega)
        rw [show a + 6 - 1 = a + 5 by omega, show a + 6 - 5 = a + 1 by omega, show a + 6 - 6 = a by omega] at hrec'
        rw [hf (a + 6), hrec', ← ih1, ← ih5, ← ih6, hf (a + 5), hf (a + 1), hf a]
        have e5 : ⌊(2 * ((a + 5 : ℕ) : ℚ) + 1) / 5⌋ = ⌊(2 * (a : ℚ) + 1) / 5⌋ + 2 := by
          have harg : (2 * ((a + 5 : ℕ) : ℚ) + 1) / 5 = (2 * (a : ℚ) + 1) / 5 + ((2 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [harg, Int.floor_add_intCast]
        have e6 : ⌊(2 * ((a + 6 : ℕ) : ℚ) + 1) / 5⌋ = ⌊(2 * ((a + 1 : ℕ) : ℚ) + 1) / 5⌋ + 2 := by
          have harg : (2 * ((a + 6 : ℕ) : ℚ) + 1) / 5 = (2 * ((a + 1 : ℕ) : ℚ) + 1) / 5 + ((2 : ℤ) : ℚ) := by
            push_cast
            ring
          rw [harg, Int.floor_add_intCast]
        rw [e5, e6]
        push_cast
        ring
  have hA : A047317 (n + 1) = P6404990749782166978.a n := by
    show P6404990749782166978.a (n + 1 - 1) = P6404990749782166978.a n
    congr 1
  rw [hA]
  exact key (n + 1) n (by omega)

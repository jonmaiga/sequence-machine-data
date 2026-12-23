import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-a(n-3)]` with `a(0)=1, a(1)=2, a(2)=2` -/
theorem A047266.P17781473843559895896.correct : A047266.P17781473843559895896.Spec := by
  show ∀ n, (P17781473843559895896.a n : ℤ) = A047266 (n + 1)
  intro n
  have hf_step : ∀ m, 3 ≤ m → P17781473843559895896.f1 m = (m : ℤ) - P17781473843559895896.f1 (m - 3) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 2, 2] : List ℤ) (fun m f1 => (m : ℤ) - f1 (m - 3)) (n := m) (by simpa using hm)
    simpa [P17781473843559895896.f1, show m - 3 < m by omega] using h
  have hf0 : P17781473843559895896.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ) (fun m f1 => (m : ℤ) - f1 (m - 3)) (n := 0) (by norm_num)
    simpa [P17781473843559895896.f1] using h
  have hf1 : P17781473843559895896.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ) (fun m f1 => (m : ℤ) - f1 (m - 3)) (n := 1) (by norm_num)
    simpa [P17781473843559895896.f1] using h
  have hf2 : P17781473843559895896.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 2] : List ℤ) (fun m f1 => (m : ℤ) - f1 (m - 3)) (n := 2) (by norm_num)
    simpa [P17781473843559895896.f1] using h
  have hf3 : P17781473843559895896.f1 3 = 2 := by
    simpa [hf0] using hf_step 3 (by norm_num)
  have hf4 : P17781473843559895896.f1 4 = 2 := by
    simpa [hf1] using hf_step 4 (by norm_num)
  have hf5 : P17781473843559895896.f1 5 = 3 := by
    simpa [hf2] using hf_step 5 (by norm_num)
  have hB_step4 : ∀ k, P2940400626504877787.a (k + 4) = P2940400626504877787.a (k + 3) + P2940400626504877787.a (k + 1) - P2940400626504877787.a k := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ) (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := k + 4) (by simpa using Nat.le_add_left 4 k)
    simpa [P2940400626504877787.a, show k + 4 - 1 < k + 4 by omega, show k + 4 - 3 < k + 4 by omega, show k + 4 - 4 < k + 4 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega] using h
  have hB0 : P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 0) (by norm_num)
    simpa [P2940400626504877787.a] using h
  have hB1 : P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 1) (by norm_num)
    simpa [P2940400626504877787.a] using h
  have hB2 : P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 2) (by norm_num)
    simpa [P2940400626504877787.a] using h
  have hB3v : P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ) (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) (n := 3) (by norm_num)
    simpa [P2940400626504877787.a] using h
  have hBstep3 : ∀ m, P2940400626504877787.a (m + 3) = P2940400626504877787.a m + 6 := by
    intro m
    induction m with
    | zero => simp [hB0, hB3v]
    | succ k ih =>
      show P2940400626504877787.a (k + 1 + 3) = P2940400626504877787.a (k + 1) + 6
      rw [show k + 1 + 3 = k + 4 by omega, hB_step4 k, ih]
      ring
  have hBform : ∀ k, P2940400626504877787.a (3 * k) = 6 * (k : ℤ) ∧ P2940400626504877787.a (3 * k + 1) = 6 * (k : ℤ) + 1 ∧ P2940400626504877787.a (3 * k + 2) = 6 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero => simp [hB0, hB1, hB2]
    | succ k ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      show P2940400626504877787.a (3 * (k + 1)) = 6 * ((k + 1 : ℕ) : ℤ) ∧ P2940400626504877787.a (3 * (k + 1) + 1) = 6 * ((k + 1 : ℕ) : ℤ) + 1 ∧ P2940400626504877787.a (3 * (k + 1) + 2) = 6 * ((k + 1 : ℕ) : ℤ) + 5
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) = 3 * k + 3 by omega, hBstep3 (3 * k), i0]
        push_cast
        ring
      · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, hBstep3 (3 * k + 1), i1]
        push_cast
        ring
      · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, hBstep3 (3 * k + 2), i2]
        push_cast
        ring
  have hBnn : ∀ m, 0 ≤ P2940400626504877787.a m := by
    intro m
    obtain ⟨k, s, rfl, hs⟩ : ∃ k s, m = 3 * k + s ∧ s < 3 := ⟨m / 3, m % 3, by omega, Nat.mod_lt _ (by norm_num)⟩
    interval_cases s <;> simp only [add_zero, (hBform k).1, (hBform k).2.1, (hBform k).2.2] <;> omega
  have hf6 : ∀ k, P17781473843559895896.f1 (6 * k) = 3 * (k : ℤ) + 1 ∧ P17781473843559895896.f1 (6 * k + 1) = 3 * (k : ℤ) + 2 ∧ P17781473843559895896.f1 (6 * k + 2) = 3 * (k : ℤ) + 2 ∧ P17781473843559895896.f1 (6 * k + 3) = 3 * (k : ℤ) + 2 ∧ P17781473843559895896.f1 (6 * k + 4) = 3 * (k : ℤ) + 2 ∧ P17781473843559895896.f1 (6 * k + 5) = 3 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero => norm_num [hf0, hf1, hf2, hf3, hf4, hf5]
    | succ k ih =>
      obtain ⟨i0, i1, i2, i3, i4, i5⟩ := ih
      have e0 : P17781473843559895896.f1 (6 * (k + 1)) = 3 * ((k + 1 : ℕ) : ℤ) + 1 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) - 3 = 6 * k + 3 by omega, i3]
        push_cast
        ring
      have e1 : P17781473843559895896.f1 (6 * (k + 1) + 1) = 3 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) + 1 - 3 = 6 * k + 4 by omega, i4]
        push_cast
        ring
      have e2 : P17781473843559895896.f1 (6 * (k + 1) + 2) = 3 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) + 2 - 3 = 6 * k + 5 by omega, i5]
        push_cast
        ring
      have e3 : P17781473843559895896.f1 (6 * (k + 1) + 3) = 3 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) + 3 - 3 = 6 * (k + 1) by omega, e0]
        push_cast
        ring
      have e4 : P17781473843559895896.f1 (6 * (k + 1) + 4) = 3 * ((k + 1 : ℕ) : ℤ) + 2 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) + 4 - 3 = 6 * (k + 1) + 1 by omega, e1]
        push_cast
        ring
      have e5 : P17781473843559895896.f1 (6 * (k + 1) + 5) = 3 * ((k + 1 : ℕ) : ℤ) + 3 := by
        rw [hf_step _ (by omega), show 6 * (k + 1) + 5 - 3 = 6 * (k + 1) + 2 by omega, e2]
        push_cast
        ring
      exact ⟨e0, e1, e2, e3, e4, e5⟩
  have hthr : ∀ (m j : ℕ), (m : ℤ) < P17781473843559895896.f1 j ↔ P2940400626504877787.a m ≤ (j : ℤ) := by
    intro m j
    obtain ⟨k, s, rfl, hs⟩ : ∃ k s, m = 3 * k + s ∧ s < 3 := ⟨m / 3, m % 3, by omega, Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨q, t, rfl, ht⟩ : ∃ q t, j = 6 * q + t ∧ t < 6 := ⟨j / 6, j % 6, by omega, Nat.mod_lt _ (by norm_num)⟩
    interval_cases s <;> interval_cases t <;> simp only [add_zero, (hBform k).1, (hBform k).2.1, (hBform k).2.2, (hf6 q).1, (hf6 q).2.1, (hf6 q).2.2.1, (hf6 q).2.2.2.1, (hf6 q).2.2.2.2.1, (hf6 q).2.2.2.2.2] <;> push_cast <;> omega
  set mm := Int.toNat (P2940400626504877787.a n) with hmm
  have hmm_cast : (mm : ℤ) = P2940400626504877787.a n := by
    rw [hmm]
    have hnn := hBnn n
    omega
  have hpB : (fun j => (n : ℤ) < P17781473843559895896.f1 j) mm := (hthr n mm).mpr (by omega)
  have hmin : ∀ j, j < mm → ¬ (n : ℤ) < P17781473843559895896.f1 j := by
    intro j hj hlt
    have hle := (hthr n j).mp hlt
    have hjc : (j : ℤ) < (mm : ℤ) := by exact_mod_cast hj
    omega
  have hcount : Nat.count (fun j => (n : ℤ) < P17781473843559895896.f1 j) mm = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact hmin j hj
  have ha : P17781473843559895896.a n = mm := by
    have hnth : Nat.nth (fun j => (n : ℤ) < P17781473843559895896.f1 j) (Nat.count (fun j => (n : ℤ) < P17781473843559895896.f1 j) mm) = mm := Nat.nth_count hpB
    rw [hcount] at hnth
    simpa [P17781473843559895896.a, SequenceMachineLib.nth_eq] using hnth
  have htarget : A047266 (n + 1) = P2940400626504877787.a n := by simp [A047266]
  rw [htarget, ha, hmm_cast]

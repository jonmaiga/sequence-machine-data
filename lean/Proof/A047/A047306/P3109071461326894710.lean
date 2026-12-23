import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-1)+a(n-6)-a(n-7)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=7` -/
theorem A047306.P3109071461326894710.correct : A047306.P3109071461326894710.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    have hR : ∀ k : ℕ, A047306 (k + 1) =
        ((k : ℤ) + 1) + ⌊(((k : ℤ) - 1 : ℚ) / 6)⌋ := by
      intro k
      simp [A047306, P11163622498851156011.a]
    have IHf : ∀ k : ℕ, k < n → P3109071461326894710.a k =
        ((k : ℤ) + 1) + ⌊(((k : ℤ) - 1 : ℚ) / 6)⌋ := by
      intro k hk
      rw [IH k hk, hR k]
    have ha_def : P3109071461326894710.a =
        SequenceMachineLib.rec ([0, 2, 3, 4, 5, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) := rfl
    by_cases hn : n < 7
    · rw [hR n]
      have hlen : n < ([0, 2, 3, 4, 5, 6, 7] : List ℤ).length := by
        simpa using hn
      have hrec := SequenceMachineLib.rec_of_lt
        ([0, 2, 3, 4, 5, 6, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) hlen
      rw [ha_def, hrec]
      interval_cases n <;> first | decide | norm_num | rfl | simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have hlen : ([0, 2, 3, 4, 5, 6, 7] : List ℤ).length ≤ m + 7 := by
        have h7 : ([0, 2, 3, 4, 5, 6, 7] : List ℤ).length = 7 := rfl
        omega
      have hstep : P3109071461326894710.a (m + 7) =
          P3109071461326894710.a (m + 6) +
          P3109071461326894710.a (m + 1) -
          P3109071461326894710.a m := by
        rw [ha_def, SequenceMachineLib.rec_of_le
          ([0, 2, 3, 4, 5, 6, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) hlen]
        simp [show m + 7 - 1 = m + 6 by omega,
          show m + 7 - 6 = m + 1 by omega,
          show m + 7 - 7 = m by omega,
          show m + 6 < m + 7 by omega,
          show m + 1 < m + 7 by omega,
          show m < m + 7 by omega]
      have harg6 : ((((m + 6 : ℕ) : ℤ) - 1 : ℚ) / 6) =
          (((m : ℚ) - 1) / 6) + 1 := by push_cast; ring
      have harg1 : ((((m + 1 : ℕ) : ℤ) - 1 : ℚ) / 6) =
          (m : ℚ) / 6 := by push_cast; ring
      have harg0 : (((m : ℤ) - 1 : ℚ) / 6) =
          ((m : ℚ) - 1) / 6 := by push_cast; ring
      have harg7 : ((((m + 7 : ℕ) : ℤ) - 1 : ℚ) / 6) =
          (m : ℚ) / 6 + 1 := by push_cast; ring
      have e6 : P3109071461326894710.a (m + 6) =
          ((m : ℤ) + 7) + (⌊(((m : ℚ) - 1) / 6)⌋ + 1) := by
        rw [IHf (m + 6) (by omega), harg6, Int.floor_add_one]
        push_cast; ring
      have e1 : P3109071461326894710.a (m + 1) =
          ((m : ℤ) + 2) + ⌊((m : ℚ) / 6)⌋ := by
        rw [IHf (m + 1) (by omega), harg1]
        push_cast; ring
      have e0 : P3109071461326894710.a m =
          ((m : ℤ) + 1) + ⌊(((m : ℚ) - 1) / 6)⌋ := by
        rw [IHf m (by omega), harg0]
      have eR : A047306 (m + 7 + 1) =
          ((m : ℤ) + 8) + (⌊((m : ℚ) / 6)⌋ + 1) := by
        rw [hR (m + 7), harg7, Int.floor_add_one]
        push_cast; ring
      rw [hstep, e6, e1, e0, eR]
      omega

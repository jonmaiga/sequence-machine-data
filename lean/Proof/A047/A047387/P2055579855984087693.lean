import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047387.P2055579855984087693.correct : A047387.P2055579855984087693.Spec := by
  have hf0 : P2055579855984087693.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 0) (by norm_num)
    simpa [P2055579855984087693.f1] using h
  have hf1 : P2055579855984087693.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 1) (by norm_num)
    simpa [P2055579855984087693.f1] using h
  have hf2 : P2055579855984087693.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 2) (by norm_num)
    simpa [P2055579855984087693.f1] using h
  have hf3 : P2055579855984087693.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 3) (by norm_num)
    simpa [P2055579855984087693.f1] using h
  have hf_rec : ∀ n, 4 ≤ n →
      P2055579855984087693.f1 n = P2055579855984087693.f1 (n - 3) % n := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 1, 3, 3] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P2055579855984087693.f1, hlt] using h
  have hf_le : ∀ n, P2055579855984087693.f1 n ≤ 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with
          rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3]
      · have hk : 4 ≤ n := by omega
        rw [hf_rec n hk]
        have h1 := ih (n - 3) (by omega)
        exact le_trans (Nat.mod_le _ _) h1
  have hf_step : ∀ n, 4 ≤ n →
      P2055579855984087693.f1 n = P2055579855984087693.f1 (n - 3) := by
    intro n hn
    rw [hf_rec n hn]
    apply Nat.mod_eq_of_lt
    have h1 := hf_le (n - 3)
    omega
  have hb0 : A047387.P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb1 : A047387.P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb2 : A047387.P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb3 : A047387.P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047387.P11567559832869142688.a] using h
  have hb_rec : ∀ n, 4 ≤ n →
      A047387.P11567559832869142688.a n =
        A047387.P11567559832869142688.a (n - 1) +
          A047387.P11567559832869142688.a (n - 3) -
            A047387.P11567559832869142688.a (n - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h2 : k - 3 < k := by omega
    have h3 : k - 4 < k := by omega
    simpa [A047387.P11567559832869142688.a, h1, h2, h3] using h
  have ha0 : P2055579855984087693.a 0 = 1 := by
    simp [P2055579855984087693.a, hf0, hf1, hf2, hf3]
  have ha1 : P2055579855984087693.a 1 = 2 := by
    simp [P2055579855984087693.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha2 : P2055579855984087693.a 2 = 5 := by
    simp [P2055579855984087693.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha3 : P2055579855984087693.a 3 = 8 := by
    simp [P2055579855984087693.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have ha_succ : ∀ k, P2055579855984087693.a (k + 1) =
      P2055579855984087693.a k + P2055579855984087693.f1 (k + 1) := by
    intro k
    simp only [P2055579855984087693.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_succ_int : ∀ k, ((P2055579855984087693.a (k + 1) : ℕ) : ℤ) =
      ((P2055579855984087693.a k : ℕ) : ℤ) +
        ((P2055579855984087693.f1 (k + 1) : ℕ) : ℤ) := by
    intro k
    have h := ha_succ k
    exact_mod_cast h
  have key : ∀ n, ((P2055579855984087693.a n : ℕ) : ℤ) =
      A047387.P11567559832869142688.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with
          rfl | rfl | rfl | rfl
        · simp [ha0, hb0]
        · simp [ha1, hb1]
        · simp [ha2, hb2]
        · simp [ha3, hb3]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have ih_m := ih m (by omega)
        have ih_m1 := ih (m + 1) (by omega)
        have ih_m3 := ih (m + 3) (by omega)
        have hsucc_m := ha_succ_int m
        have hsucc_m3 := ha_succ_int (m + 3)
        have e_m3 : m + 3 + 1 = m + 4 := by omega
        rw [e_m3] at hsucc_m3
        have hfper : P2055579855984087693.f1 (m + 4) =
            P2055579855984087693.f1 (m + 1) := by
          have h := hf_step (m + 4) (by omega)
          rwa [show m + 4 - 3 = m + 1 by omega] at h
        have hfper_int : ((P2055579855984087693.f1 (m + 4) : ℕ) : ℤ) =
            ((P2055579855984087693.f1 (m + 1) : ℕ) : ℤ) := by
          exact_mod_cast hfper
        have hb := hb_rec (m + 4) (by omega)
        rw [show m + 4 - 1 = m + 3 by omega,
          show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega] at hb
        omega
  intro n
  exact key n

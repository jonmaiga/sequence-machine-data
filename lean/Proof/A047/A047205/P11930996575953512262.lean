import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-3)%n]` with `a(0)=0, a(1)=3, a(2)=1, a(3)=1` -/
theorem A047205.P11930996575953512262.correct : A047205.P11930996575953512262.Spec := by
  have hf0 : P11930996575953512262.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 0) (by norm_num)
    simpa [P11930996575953512262.f1] using h
  have hf1 : P11930996575953512262.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 1) (by norm_num)
    simpa [P11930996575953512262.f1] using h
  have hf2 : P11930996575953512262.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 2) (by norm_num)
    simpa [P11930996575953512262.f1] using h
  have hf3 : P11930996575953512262.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := 3) (by norm_num)
    simpa [P11930996575953512262.f1] using h
  have hb0 : A047205.P15681585372041631801.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb1 : A047205.P15681585372041631801.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb2 : A047205.P15681585372041631801.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hb3 : A047205.P15681585372041631801.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047205.P15681585372041631801.a] using h
  have hf_step : ∀ k, 4 ≤ k → P11930996575953512262.f1 k =
      P11930996575953512262.f1 (k - 3) % k := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 3, 1, 1] : List ℕ)
      (fun n f1 => f1 (n - 3) % n) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P11930996575953512262.f1, hlt] using h
  have hb_step : ∀ k, 4 ≤ k → A047205.P15681585372041631801.a k =
      A047205.P15681585372041631801.a (k - 1) +
      A047205.P15681585372041631801.a (k - 3) -
      A047205.P15681585372041631801.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047205.P15681585372041631801.a, h1, h3, h4] using h
  have hf_le : ∀ k, P11930996575953512262.f1 k ≤ 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [hf0, hf1, hf2, hf3]
      · push_neg at hk
        rw [hf_step k hk]
        exact le_trans (Nat.mod_le _ _) (ih (k - 3) (by omega))
  have hf_period : ∀ k, 4 ≤ k → P11930996575953512262.f1 k =
      P11930996575953512262.f1 (k - 3) := by
    intro k hk
    rw [hf_step k hk]
    apply Nat.mod_eq_of_lt
    have hle := hf_le (k - 3)
    omega
  have ha_eq : ∀ n, P11930996575953512262.a n =
      ∑ j ∈ Finset.range (n + 1), P11930996575953512262.f1 j := by
    intro n
    simp [P11930996575953512262.a]
  have ha_succ : ∀ m, 1 ≤ m → P11930996575953512262.a m =
      P11930996575953512262.a (m - 1) + P11930996575953512262.f1 m := by
    intro m hm
    have h : m - 1 + 1 = m := by omega
    rw [ha_eq m, ha_eq (m - 1), h, Finset.sum_range_succ]
  have ha0 : P11930996575953512262.a 0 = 0 := by
    simp [ha_eq, Finset.sum_range_succ, hf0]
  have ha1 : P11930996575953512262.a 1 = 3 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1]
  have ha2 : P11930996575953512262.a 2 = 4 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : P11930996575953512262.a 3 = 5 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hmain : ∀ n, (P11930996575953512262.a n : ℤ) =
      A047205.P15681585372041631801.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · push_neg at hn
        have ih1 : (P11930996575953512262.a (n - 1) : ℤ) =
            A047205.P15681585372041631801.a (n - 1) := ih (n - 1) (by omega)
        have ih3 : (P11930996575953512262.a (n - 3) : ℤ) =
            A047205.P15681585372041631801.a (n - 3) := ih (n - 3) (by omega)
        have ih4 : (P11930996575953512262.a (n - 4) : ℤ) =
            A047205.P15681585372041631801.a (n - 4) := ih (n - 4) (by omega)
        have ha_n : P11930996575953512262.a n =
            P11930996575953512262.a (n - 1) +
            P11930996575953512262.f1 (n - 3) := by
          rw [ha_succ n (by omega), hf_period n hn]
        have ha_3 : P11930996575953512262.a (n - 3) =
            P11930996575953512262.a (n - 4) +
            P11930996575953512262.f1 (n - 3) := by
          have hsub : n - 3 - 1 = n - 4 := by omega
          rw [ha_succ (n - 3) (by omega), hsub]
        have e1 : (P11930996575953512262.a n : ℤ) =
            (P11930996575953512262.a (n - 1) : ℤ) +
            (P11930996575953512262.f1 (n - 3) : ℤ) := by
          exact_mod_cast ha_n
        have e2 : (P11930996575953512262.a (n - 3) : ℤ) =
            (P11930996575953512262.a (n - 4) : ℤ) +
            (P11930996575953512262.f1 (n - 3) : ℤ) := by
          exact_mod_cast ha_3
        rw [hb_step n hn, ← ih1, ← ih3, ← ih4, e1, e2]
        ring
  intro n
  simpa [A047205] using hmain n

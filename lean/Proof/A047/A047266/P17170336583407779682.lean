import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(5, dr(3*n))]` -/
theorem A047266.P17170336583407779682.correct : A047266.P17170336583407779682.Spec := by
  unfold P17170336583407779682.Spec
  have hf : ∀ m, 1 ≤ m → P17170336583407779682.f1 m =
      if m % 3 = 2 then 4 else 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hn : m < 4
      · interval_cases m <;> decide
      · obtain ⟨k, rfl, hk1⟩ : ∃ k, m = k + 3 ∧ 1 ≤ k :=
          ⟨m - 3, by omega, by omega⟩
        have hne1 : (3 * ((k + 3 : ℕ) : ℤ)) ≠ 0 := by
          refine mul_ne_zero (by norm_num) ?_
          exact_mod_cast (by omega : k + 3 ≠ 0)
        have hne2 : (3 * (k : ℤ)) ≠ 0 := by
          refine mul_ne_zero (by norm_num) ?_
          exact_mod_cast (by omega : k ≠ 0)
        have e1 : (3 * ((k + 3 : ℕ) : ℤ)).natAbs = 3 * (k + 3) := by
          rw [Int.natAbs_mul]
          have hb : (((k + 3 : ℕ) : ℤ).natAbs) = k + 3 := by omega
          rw [hb]
          norm_num
        have e2 : (3 * (k : ℤ)).natAbs = 3 * k := by
          rw [Int.natAbs_mul]
          have hb : ((k : ℤ).natAbs) = k := by omega
          rw [hb]
          norm_num
        have hdr : SequenceMachineLib.digitalRoot (3 * ((k + 3 : ℕ) : ℤ)) =
            SequenceMachineLib.digitalRoot (3 * (k : ℤ)) := by
          unfold SequenceMachineLib.digitalRoot
          rw [if_neg hne1, if_neg hne2, e1, e2]
          omega
        have hper : P17170336583407779682.f1 (k + 3) =
            P17170336583407779682.f1 k := by
          unfold P17170336583407779682.f1
          simp only [SequenceMachineLib.memo_apply]
          rw [hdr]
        rw [hper]
        have ihk := ih k (by omega) hk1
        rw [ihk]
        have hmod : (k + 3) % 3 = k % 3 := by omega
        rw [hmod]
  have hsum : ∀ m, 1 ≤ m → P17170336583407779682.a m =
      P17170336583407779682.a (m - 1) + P17170336583407779682.f1 m := by
    intro m hm
    simp only [P17170336583407779682.a, SequenceMachineLib.memo_apply]
    rw [show m - 1 + 1 = m by omega, Finset.sum_range_succ]
  have hf0 : P17170336583407779682.f1 0 = 0 := by decide
  have hf1 : P17170336583407779682.f1 1 = 1 := by
    have h := hf 1 (by norm_num)
    simpa using h
  have hf2 : P17170336583407779682.f1 2 = 4 := by
    have h := hf 2 (by norm_num)
    simpa using h
  have hf3 : P17170336583407779682.f1 3 = 1 := by
    have h := hf 3 (by norm_num)
    simpa using h
  have ha0 : P17170336583407779682.a 0 = 0 := by
    simp [P17170336583407779682.a, hf0]
  have ha1 : P17170336583407779682.a 1 = 1 := by
    have h := hsum 1 (by norm_num)
    simpa [ha0, hf1] using h
  have ha2 : P17170336583407779682.a 2 = 5 := by
    have h := hsum 2 (by norm_num)
    simpa [ha1, hf2] using h
  have ha3 : P17170336583407779682.a 3 = 6 := by
    have h := hsum 3 (by norm_num)
    simpa [ha2, hf3] using h
  have hb0 : P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 1, 5, 6] : List ℤ).length by decide)
    simpa [P2940400626504877787.a] using h
  have hb1 : P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 1, 5, 6] : List ℤ).length by decide)
    simpa [P2940400626504877787.a] using h
  have hb2 : P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 1, 5, 6] : List ℤ).length by decide)
    simpa [P2940400626504877787.a] using h
  have hb3 : P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 1, 5, 6] : List ℤ).length by decide)
    simpa [P2940400626504877787.a] using h
  have key : ∀ n, ((P17170336583407779682.a n : ℤ)) =
      P2940400626504877787.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · simp [ha0, hb0]
        · simp [ha1, hb1]
        · simp [ha2, hb2]
        · simp [ha3, hb3]
      · have hn4 : 4 ≤ n := by omega
        have hb_step : P2940400626504877787.a n =
            P2940400626504877787.a (n - 1) + P2940400626504877787.a (n - 3) -
            P2940400626504877787.a (n - 4) := by
          have hlen : ([0, 1, 5, 6] : List ℤ).length ≤ n := by
            show 4 ≤ n
            omega
          have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          have c1 : n - 1 < n := by omega
          have c2 : n - 3 < n := by omega
          have c3 : n - 4 < n := by omega
          simpa [P2940400626504877787.a, c1, c2, c3] using h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hAn : ((P17170336583407779682.a n : ℤ)) =
            ((P17170336583407779682.a (n - 1) : ℤ)) +
            ((P17170336583407779682.f1 n : ℤ)) := by
          exact_mod_cast hsum n (by omega)
        have hA3 : ((P17170336583407779682.a (n - 3) : ℤ)) =
            ((P17170336583407779682.a (n - 4) : ℤ)) +
            ((P17170336583407779682.f1 (n - 3) : ℤ)) := by
          have h := hsum (n - 3) (by omega)
          rw [show n - 3 - 1 = n - 4 by omega] at h
          exact_mod_cast h
        have hf_eq_nat : P17170336583407779682.f1 n =
            P17170336583407779682.f1 (n - 3) := by
          have e1 := hf n (by omega)
          have e2 := hf (n - 3) (by omega)
          have hmod : n % 3 = (n - 3) % 3 := by omega
          rw [hmod] at e1
          rw [e1, e2]
        have hf_eq : ((P17170336583407779682.f1 n : ℤ)) =
            ((P17170336583407779682.f1 (n - 3) : ℤ)) := by
          exact_mod_cast hf_eq_nat
        rw [hb_step, ← ih1, ← ih3, ← ih4]
        omega
  intro n
  have hA : A047266 (n + 1) = P2940400626504877787.a n := by
    unfold A047266
    rw [show n + 1 - 1 = n by omega]
  rw [hA]
  exact key n

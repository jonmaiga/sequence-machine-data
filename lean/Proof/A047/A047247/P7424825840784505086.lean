import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-1-(-1)^(n+1)-2*(-1)^((n+1)*(n+2)/2))/4` -/
theorem A047247.P7424825840784505086.correct : A047247.P7424825840784505086.Spec := by
  have hdivAll : ∀ t : ℕ, 2 ∣ (t + 1) * (t + 2) := by
    intro t
    rcases Nat.even_or_odd t with ht | ht
    · obtain ⟨k, hk⟩ := ht
      refine ⟨(t + 1) * (k + 1), ?_⟩
      rw [hk]
      ring
    · obtain ⟨k, hk⟩ := ht
      refine ⟨(k + 1) * (t + 2), ?_⟩
      rw [hk]
      ring
  have hsign : ∀ t : ℕ, (-1 : ℝ) ^ ((((t + 1) * (t + 2) : ℚ) / 2 : ℝ)) =
      (-1 : ℝ) ^ ((t + 1) * (t + 2) / 2) := by
    intro t
    have hkR : (2 : ℝ) * ((((t + 1) * (t + 2) / 2 : ℕ)) : ℝ) =
        ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
      exact_mod_cast Nat.mul_div_cancel' (hdivAll t)
    have hE : (((t + 1) * (t + 2) : ℚ) / 2 : ℝ) =
        ((((t + 1) * (t + 2) / 2 : ℕ)) : ℝ) := by
      push_cast
      linarith
    rw [hE, Real.rpow_natCast]
  have hb0 : A047247.P1831666042334594370.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    show SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 0 = 2
    simpa using h
  have hb1 : A047247.P1831666042334594370.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    show SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 1 = 3
    simpa using h
  have hb2 : A047247.P1831666042334594370.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    show SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 2 = 4
    simpa using h
  have hb3 : A047247.P1831666042334594370.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    show SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 3 = 5
    simpa using h
  have hrec : ∀ m : ℕ, A047247.P1831666042334594370.a (m + 4) =
      A047247.P1831666042334594370.a m + 6 := by
    intro m
    have h := SequenceMachineLib.rec_of_le ([2, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := m + 4)
      (by show (4 : ℕ) ≤ m + 4; omega)
    show SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) (m + 4) =
      SequenceMachineLib.rec ([2, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) m + 6
    have hlt : m < m + 4 := by omega
    have hsub : m + 4 - 4 = m := by omega
    simpa [hsub, hlt] using h
  have hA : ∀ t : ℕ, (A047247 (t + 1) : ℝ) =
      (A047247.P1831666042334594370.a t : ℝ) := by
    intro t
    simp [A047247]
  have hF : ∀ t : ℕ, P7424825840784505086.a t =
      (6 * ((t : ℝ) + 1) - 1 - (-1 : ℝ) ^ (t + 1) -
        2 * (-1 : ℝ) ^ ((t + 1) * (t + 2) / 2)) / 4 := by
    intro t
    unfold P7424825840784505086.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hsign t]
    push_cast <;> ring
  unfold P7424825840784505086.Spec
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [hF, hA] <;> simp only [hb0, hb1, hb2, hb3] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ihm := ih m (by omega)
      rw [hF m, hA m] at ihm
      rw [hF (m + 4), hA (m + 4), hrec m]
      have hpow_even : ∀ a b : ℕ, (-1 : ℝ) ^ (a + 2 * b) = (-1 : ℝ) ^ a := by
        intro a b
        rw [pow_add, pow_mul]
        simp
      have hsign1 : (-1 : ℝ) ^ (m + 4 + 1) = (-1 : ℝ) ^ (m + 1) := by
        have e : m + 4 + 1 = (m + 1) + 2 * 2 := by ring
        rw [e, hpow_even]
      have hk_eq : ((m + 4) + 1) * ((m + 4) + 2) / 2 =
          ((m + 1) * (m + 2) / 2) + 2 * (2 * m + 7) := by
        have e1 := Nat.mul_div_cancel' (hdivAll (m + 4))
        have e2 := Nat.mul_div_cancel' (hdivAll m)
        have hprod : ((m + 4) + 1) * ((m + 4) + 2) =
            (m + 1) * (m + 2) + 2 * (2 * (2 * m + 7)) := by ring
        omega
      have hsign2 : (-1 : ℝ) ^ (((m + 4) + 1) * ((m + 4) + 2) / 2) =
          (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) := by
        rw [hk_eq, hpow_even]
      rw [hsign1, hsign2]
      push_cast
      linarith [ihm]

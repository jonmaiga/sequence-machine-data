import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-3+(-1)^(n+1)-2*(-1)^((n+1)*n/2))/4` -/
theorem A047250.P5927706756962903083.correct : A047250.P5927706756962903083.Spec := by
  intro n
  have hpow : ∀ k : ℕ, (-1 : ℝ) ^ (((k + 1) * k : ℚ) / 2 : ℝ) = (-1) ^ (k * (k + 1) / 2) := by
    intro k
    obtain ⟨t, ht⟩ : Even (k * (k + 1)) := by
      rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨a * (k + 1), ?_⟩
        rw [ha]
        ring
      · refine ⟨(2 * a + 1) * (a + 1), ?_⟩
        rw [ha]
        ring
    have hdiv : k * (k + 1) / 2 = t := by omega
    have hrat : (((k + 1) * k : ℚ) / 2) = (t : ℚ) := by
      have htq : ((k * (k + 1) : ℕ) : ℚ) = (t : ℚ) + (t : ℚ) := by exact_mod_cast ht
      have hswap : (((k + 1) * k : ℚ)) = ((k * (k + 1) : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hswap, htq]
      ring
    have hreal : (((k + 1) * k : ℚ) / 2 : ℝ) = (t : ℝ) := by
      have h2 := congrArg (fun q : ℚ => (q : ℝ)) hrat
      simpa using h2
    rw [hreal, hdiv]
    simp
  have hb_step : ∀ m : ℕ, 4 ≤ m → P17730186097441094621.a m = P17730186097441094621.a (m - 4) + 6 := by
    intro m hm
    have hrec := @SequenceMachineLib.rec_of_le ℕ _ ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) m (by simpa using hm)
    simp only [P17730186097441094621.a]
    rw [hrec]
    have hlt : m - 4 < m := by omega
    simp [hlt]
  have hb0 : P17730186097441094621.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 0 (by decide)
    simpa [P17730186097441094621.a] using h
  have hb1 : P17730186097441094621.a 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 1 (by decide)
    simpa [P17730186097441094621.a] using h
  have hb2 : P17730186097441094621.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 2 (by decide)
    simpa [P17730186097441094621.a] using h
  have hb3 : P17730186097441094621.a 3 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 3, 4, 5] : List ℕ) (fun n a => a (n - 4) + 6) 3 (by decide)
    simpa [P17730186097441094621.a] using h
  simp only [P5927706756962903083.a, A047250, SequenceMachineLib.memo_apply, Nat.add_sub_cancel, Int.cast_natCast]
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [hpow, hb0, hb1, hb2, hb3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have IHm := IH m (by omega)
      have hb := hb_step (m + 4) (by omega)
      simp only [Nat.add_sub_cancel] at hb
      rw [hb, hpow (m + 4)]
      push_cast
      rw [← IHm, hpow m]
      push_cast
      have hT : (m + 4) * ((m + 4) + 1) / 2 = m * (m + 1) / 2 + 2 * (2 * m + 5) := by
        have e : (m + 4) * ((m + 4) + 1) = m * (m + 1) + (4 * m + 10) * 2 := by ring
        omega
      have h1 : (-1 : ℝ) ^ ((m + 4) + 1) = (-1 : ℝ) ^ (m + 1) := by
        have e : (m + 4) + 1 = (m + 1) + 4 := by omega
        rw [e, pow_add]
        norm_num
      have h_even_pow : (-1 : ℝ) ^ (2 * (2 * m + 5)) = 1 := by
        rw [pow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ ((m + 4) * ((m + 4) + 1) / 2) = (-1 : ℝ) ^ (m * (m + 1) / 2) := by
        rw [hT, pow_add, h_even_pow, mul_one]
      rw [h1, h2]
      ring

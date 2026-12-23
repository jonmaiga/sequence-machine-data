import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=1, a(4)=2` -/
theorem A047325.P16841737610033721418.correct : A047325.P16841737610033721418.Spec := by
  intro n
  have hf0 : P16841737610033721418.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (0 : ℕ) < ([1, 1, 3, 1, 2] : List ℕ).length by decide)
    simpa [P16841737610033721418.f1] using h
  have hf1 : P16841737610033721418.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (1 : ℕ) < ([1, 1, 3, 1, 2] : List ℕ).length by decide)
    simpa [P16841737610033721418.f1] using h
  have hf2 : P16841737610033721418.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (2 : ℕ) < ([1, 1, 3, 1, 2] : List ℕ).length by decide)
    simpa [P16841737610033721418.f1] using h
  have hf3 : P16841737610033721418.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (3 : ℕ) < ([1, 1, 3, 1, 2] : List ℕ).length by decide)
    simpa [P16841737610033721418.f1] using h
  have hf4 : P16841737610033721418.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show (4 : ℕ) < ([1, 1, 3, 1, 2] : List ℕ).length by decide)
    simpa [P16841737610033721418.f1] using h
  have hb0 : A047325.P15002469086086084953.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (0 : ℕ) < ([1, 2, 5, 6, 8] : List ℤ).length by decide)
    simpa [A047325.P15002469086086084953.a] using h
  have hb1 : A047325.P15002469086086084953.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (1 : ℕ) < ([1, 2, 5, 6, 8] : List ℤ).length by decide)
    simpa [A047325.P15002469086086084953.a] using h
  have hb2 : A047325.P15002469086086084953.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (2 : ℕ) < ([1, 2, 5, 6, 8] : List ℤ).length by decide)
    simpa [A047325.P15002469086086084953.a] using h
  have hb3 : A047325.P15002469086086084953.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (3 : ℕ) < ([1, 2, 5, 6, 8] : List ℤ).length by decide)
    simpa [A047325.P15002469086086084953.a] using h
  have hb4 : A047325.P15002469086086084953.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (4 : ℕ) < ([1, 2, 5, 6, 8] : List ℤ).length by decide)
    simpa [A047325.P15002469086086084953.a] using h
  have hf_step : ∀ k, 5 ≤ k → P16841737610033721418.f1 k = Nat.gcd 6 (P16841737610033721418.f1 (k - 4)) := by
    intro k hk
    have hlt : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 1, 3, 1, 2] : List ℕ) (fun n f1 => Nat.gcd 6 (f1 (n - 4))) (show ([1, 1, 3, 1, 2] : List ℕ).length ≤ k by simp only [List.length_cons, List.length_nil]; omega)
    simpa [hlt, P16841737610033721418.f1] using h
  have hb_step : ∀ k, 5 ≤ k → A047325.P15002469086086084953.a k = A047325.P15002469086086084953.a (k - 1) + A047325.P15002469086086084953.a (k - 4) - A047325.P15002469086086084953.a (k - 5) := by
    intro k hk
    have hlt1 : k - 1 < k := by omega
    have hlt4 : k - 4 < k := by omega
    have hlt5 : k - 5 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show ([1, 2, 5, 6, 8] : List ℤ).length ≤ k by simp only [List.length_cons, List.length_nil]; omega)
    simpa [hlt1, hlt4, hlt5, A047325.P15002469086086084953.a] using h
  have hdvd : ∀ k, P16841737610033721418.f1 k ∣ 6 := by
    intro k
    by_cases hk : k < 5
    · interval_cases k <;> simp only [hf0, hf1, hf2, hf3, hf4] <;> decide
    · have hk5 : 5 ≤ k := by omega
      rw [hf_step k hk5]
      exact Nat.gcd_dvd_left 6 _
  have hf_period : ∀ k, 5 ≤ k → P16841737610033721418.f1 k = P16841737610033721418.f1 (k - 4) := by
    intro k hk
    rw [hf_step k hk]
    exact Nat.dvd_antisymm (Nat.gcd_dvd_right 6 _) (Nat.dvd_gcd (hdvd (k - 4)) (dvd_refl _))
  have ha_succ : ∀ m, P16841737610033721418.a (m + 1) = P16841737610033721418.a m + P16841737610033721418.f1 (m + 1) := by
    intro m
    simp [P16841737610033721418.a, Finset.sum_range_succ]
  have hA : ∀ m, A047325 (m + 1) = A047325.P15002469086086084953.a m := by
    intro m
    simp [A047325]
  have key : ∀ m, (P16841737610033721418.a m : ℤ) = A047325.P15002469086086084953.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 5
      · interval_cases m <;> norm_num [P16841737610033721418.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hm5 : 5 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have ih5 := ih (m - 5) (by omega)
        have hsumZ : (P16841737610033721418.a m : ℤ) = (P16841737610033721418.a (m - 1) : ℤ) + (P16841737610033721418.f1 m : ℤ) := by
          have hnat : P16841737610033721418.a m = P16841737610033721418.a (m - 1) + P16841737610033721418.f1 m := by
            have e : m - 1 + 1 = m := by omega
            have h := ha_succ (m - 1)
            rw [e] at h
            exact h
          exact_mod_cast hnat
        have hdiffZ : (P16841737610033721418.a (m - 4) : ℤ) = (P16841737610033721418.a (m - 5) : ℤ) + (P16841737610033721418.f1 (m - 4) : ℤ) := by
          have hnat : P16841737610033721418.a (m - 4) = P16841737610033721418.a (m - 5) + P16841737610033721418.f1 (m - 4) := by
            have e : m - 5 + 1 = m - 4 := by omega
            have h := ha_succ (m - 5)
            rw [e] at h
            exact h
          exact_mod_cast hnat
        have hfZ : (P16841737610033721418.f1 m : ℤ) = (P16841737610033721418.f1 (m - 4) : ℤ) := by
          rw [hf_period m hm5]
        have hb_eq := hb_step m hm5
        linarith [ih1, ih4, ih5, hb_eq, hfZ, hsumZ, hdiffZ]
  rw [hA n]
  exact key n

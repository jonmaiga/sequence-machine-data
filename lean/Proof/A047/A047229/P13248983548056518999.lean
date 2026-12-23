import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(a(n-2))!]` with `a(0)=0, a(1)=2` -/
theorem A047229.P13248983548056518999.correct : A047229.P13248983548056518999.Spec := by
  have hf0 : A047229.P13248983548056518999.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (f1 (n - 2)))) 0 (by decide)
    simpa [A047229.P13248983548056518999.f1] using h
  have hf1 : A047229.P13248983548056518999.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([0, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (f1 (n - 2)))) 1 (by decide)
    simpa [A047229.P13248983548056518999.f1] using h
  have hrec : ∀ k : ℕ, 2 ≤ k →
      A047229.P13248983548056518999.f1 (k - 2) < k →
      A047229.P13248983548056518999.f1 k =
        Nat.factorial (A047229.P13248983548056518999.f1
          (A047229.P13248983548056518999.f1 (k - 2))) := by
    intro k hk2 hbound
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([0, 2] : List ℕ)
      (fun n f1 => Nat.factorial (f1 (f1 (n - 2)))) k (by simpa using hk2)
    have hlt : k - 2 < k := by omega
    have hbound' : SequenceMachineLib.rec ([0, 2] : List ℕ)
        (fun n f1 => Nat.factorial (f1 (f1 (n - 2)))) (k - 2) < k := hbound
    simpa [A047229.P13248983548056518999.f1, hlt, hbound'] using h
  have hf2 : A047229.P13248983548056518999.f1 2 = 1 := by
    have hb : A047229.P13248983548056518999.f1 (2 - 2) < 2 := by
      simp [hf0]
    have h := hrec 2 (by norm_num) hb
    simpa [hf0] using h
  have hf_form : ∀ n : ℕ, A047229.P13248983548056518999.f1 n =
      if n = 0 then 0 else if n % 4 = 2 ∨ n % 4 = 3 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [hf0]
      by_cases hn1 : n = 1
      · subst hn1
        simp [hf1]
      by_cases hn2eq : n = 2
      · subst hn2eq
        simp [hf2]
      have hn2 : 2 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      have hm0 : ¬ (n - 2 = 0) := by omega
      have ih_m := ih (n - 2) (by omega)
      have hbound : A047229.P13248983548056518999.f1 (n - 2) < n := by
        rw [ih_m]
        split_ifs <;> omega
      have hrec_n := hrec n hn2 hbound
      rw [hrec_n, ih_m]
      by_cases hmod : (n - 2) % 4 = 2 ∨ (n - 2) % 4 = 3
      · have hnmod : ¬ (n % 4 = 2 ∨ n % 4 = 3) := by omega
        rw [if_neg hm0, if_pos hmod, hf1, if_neg hn0, if_neg hnmod] <;> decide
      · have hnmod : n % 4 = 2 ∨ n % 4 = 3 := by omega
        rw [if_neg hm0, if_neg hmod, hf2, if_neg hn0, if_pos hnmod] <;> decide
  have hf3 : A047229.P13248983548056518999.f1 3 = 1 := by
    rw [hf_form 3]
    decide
  have hf4 : A047229.P13248983548056518999.f1 4 = 2 := by
    rw [hf_form 4]
    decide
  have hb0 : A047229.P14164567933214653390.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 (by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb1 : A047229.P14164567933214653390.a 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 (by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb2 : A047229.P14164567933214653390.a 2 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 (by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb3 : A047229.P14164567933214653390.a 3 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 (by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb4 : A047229.P14164567933214653390.a 4 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 (by decide)
    simpa [A047229.P14164567933214653390.a] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k →
      A047229.P14164567933214653390.a k =
        A047229.P14164567933214653390.a (k - 1) +
          A047229.P14164567933214653390.a (k - 4) -
          A047229.P14164567933214653390.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 2, 3, 4, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [A047229.P14164567933214653390.a, h1, h4, h5] using h
  have ha_def : ∀ n : ℕ, A047229.P13248983548056518999.a n =
      ∑ j ∈ Finset.range (n + 1), A047229.P13248983548056518999.f1 j := by
    intro n
    simp [A047229.P13248983548056518999.a]
  have ha_step : ∀ m : ℕ, 1 ≤ m →
      (A047229.P13248983548056518999.a m : ℤ) =
        (A047229.P13248983548056518999.a (m - 1) : ℤ) +
          (A047229.P13248983548056518999.f1 m : ℤ) := by
    intro m hm
    have hm1 : (m - 1) + 1 = m := by omega
    rw [ha_def m, ha_def (m - 1), hm1, Finset.sum_range_succ, Nat.cast_add]
  have hmain : ∀ n : ℕ, (A047229.P13248983548056518999.a n : ℤ) =
      A047229.P14164567933214653390.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;>
          simp [ha_def, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4,
            hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have hfn : (A047229.P13248983548056518999.f1 n : ℤ) =
            (A047229.P13248983548056518999.f1 (n - 4) : ℤ) := by
          have hmod : (n - 4) % 4 = n % 4 := by omega
          have hn0 : n ≠ 0 := by omega
          have hn40 : n - 4 ≠ 0 := by omega
          rw [hf_form n, hf_form (n - 4), if_neg hn0, if_neg hn40, hmod]
        rw [ha_step n (by omega), ih (n - 1) (by omega), hb_rec n hn5,
          ← ih (n - 4) (by omega), ← ih (n - 5) (by omega),
          ha_step (n - 4) (by omega), show n - 4 - 1 = n - 5 by omega, hfn]
        ring
  intro n
  rw [hmain n]
  simp [A047229]

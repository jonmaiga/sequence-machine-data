import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, a(n-3))]` with `a(0)=0, a(1)=2, a(2)=1` -/
theorem A047359.P15452278657286541421.correct : A047359.P15452278657286541421.Spec := by
  intro n
  have hf0 : P15452278657286541421.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (0 : ℕ) < ([0, 2, 1] : List ℕ).length by decide)
    simpa [P15452278657286541421.f1] using h
  have hf1 : P15452278657286541421.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (1 : ℕ) < ([0, 2, 1] : List ℕ).length by decide)
    simpa [P15452278657286541421.f1] using h
  have hf2 : P15452278657286541421.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (2 : ℕ) < ([0, 2, 1] : List ℕ).length by decide)
    simpa [P15452278657286541421.f1] using h
  have hf : ∀ k, P15452278657286541421.f1 k =
      if k = 0 then 0 else if k % 3 = 0 then 4 else if k % 3 = 1 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [hf0]
        decide
      · by_cases hk1 : k = 1
        · subst hk1
          rw [hf1]
          decide
        · by_cases hk2 : k = 2
          · subst hk2
            rw [hf2]
            decide
          · have hk_ge : 3 ≤ k := by omega
            have hstep : P15452278657286541421.f1 k =
                Nat.gcd 4 (P15452278657286541421.f1 (k - 3)) := by
              have hlt : k - 3 < k := by omega
              have h := SequenceMachineLib.rec_of_le ([0, 2, 1] : List ℕ)
                (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
                (show ([0, 2, 1] : List ℕ).length ≤ k by simp only [List.length_cons, List.length_nil]; omega)
              simpa [hlt, P15452278657286541421.f1] using h
            have hprev := ih (k - 3) (by omega)
            by_cases hsub0 : k - 3 = 0
            · have hk3 : k = 3 := by omega
              subst hk3
              rw [hstep]
              show Nat.gcd 4 (P15452278657286541421.f1 0) = 4
              rw [hf0]
              decide
            · rw [hstep, hprev, if_neg hsub0, if_neg hk0]
              by_cases hm0 : k % 3 = 0
              · have hm0' : (k - 3) % 3 = 0 := by omega
                rw [if_pos hm0', if_pos hm0]
                decide
              · by_cases hm1 : k % 3 = 1
                · have hm1' : (k - 3) % 3 = 1 := by omega
                  have hm0' : ¬ (k - 3) % 3 = 0 := by omega
                  rw [if_neg hm0', if_pos hm1', if_neg hm0, if_pos hm1]
                  decide
                · have hm0' : ¬ (k - 3) % 3 = 0 := by omega
                  have hm1' : ¬ (k - 3) % 3 = 1 := by omega
                  rw [if_neg hm0', if_neg hm1', if_neg hm0, if_neg hm1]
                  decide
  have hf3 : P15452278657286541421.f1 3 = 4 := by
    rw [hf 3]
    decide
  have hb0 : P14873890226332443488.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 2, 3, 7] : List ℤ).length by decide)
    simpa [P14873890226332443488.a] using h
  have hb1 : P14873890226332443488.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 2, 3, 7] : List ℤ).length by decide)
    simpa [P14873890226332443488.a] using h
  have hb2 : P14873890226332443488.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 2, 3, 7] : List ℤ).length by decide)
    simpa [P14873890226332443488.a] using h
  have hb3 : P14873890226332443488.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 2, 3, 7] : List ℤ).length by decide)
    simpa [P14873890226332443488.a] using h
  have key : ∀ n, (P15452278657286541421.a n : ℤ) =
      P14873890226332443488.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · have ha : P15452278657286541421.a 0 = 0 := by
            simp [P15452278657286541421.a, Finset.sum_range_succ, hf0]
          rw [ha, hb0]
          simp
        · have ha : P15452278657286541421.a 1 = 2 := by
            simp [P15452278657286541421.a, Finset.sum_range_succ, hf0, hf1]
          rw [ha, hb1]
          simp
        · have ha : P15452278657286541421.a 2 = 3 := by
            simp [P15452278657286541421.a, Finset.sum_range_succ, hf0, hf1, hf2]
          rw [ha, hb2]
          simp
        · have ha : P15452278657286541421.a 3 = 7 := by
            simp [P15452278657286541421.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
          rw [ha, hb3]
          simp
      · have hn_ge : 4 ≤ n := by omega
        have hb_step : P14873890226332443488.a n =
            P14873890226332443488.a (n - 1) + P14873890226332443488.a (n - 3) -
              P14873890226332443488.a (n - 4) := by
          have hlt1 : n - 1 < n := by omega
          have hlt3 : n - 3 < n := by omega
          have hlt4 : n - 4 < n := by omega
          have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
            (show ([0, 2, 3, 7] : List ℤ).length ≤ n by simp only [List.length_cons, List.length_nil]; omega)
          simpa [hlt1, hlt3, hlt4, P14873890226332443488.a] using h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ha_n : P15452278657286541421.a n =
            P15452278657286541421.a (n - 1) + P15452278657286541421.f1 n := by
          have h1 : P15452278657286541421.a ((n - 1) + 1) =
              P15452278657286541421.a (n - 1) + P15452278657286541421.f1 ((n - 1) + 1) := by
            simp [P15452278657286541421.a, Finset.sum_range_succ]
          have e : n - 1 + 1 = n := by omega
          simpa only [e] using h1
        have ha_n3 : P15452278657286541421.a (n - 3) =
            P15452278657286541421.a (n - 4) + P15452278657286541421.f1 (n - 3) := by
          have h1 : P15452278657286541421.a ((n - 4) + 1) =
              P15452278657286541421.a (n - 4) + P15452278657286541421.f1 ((n - 4) + 1) := by
            simp [P15452278657286541421.a, Finset.sum_range_succ]
          have e : n - 4 + 1 = n - 3 := by omega
          simpa only [e] using h1
        have hf_eq : P15452278657286541421.f1 n =
            P15452278657286541421.f1 (n - 3) := by
          rw [hf n, hf (n - 3)]
          have hn0 : n ≠ 0 := by omega
          have hs0 : n - 3 ≠ 0 := by omega
          rw [if_neg hn0, if_neg hs0]
          by_cases hm0 : n % 3 = 0
          · have hm0' : (n - 3) % 3 = 0 := by omega
            rw [if_pos hm0, if_pos hm0']
          · by_cases hm1 : n % 3 = 1
            · have hm1' : (n - 3) % 3 = 1 := by omega
              have hm0' : ¬ (n - 3) % 3 = 0 := by omega
              rw [if_neg hm0, if_pos hm1, if_neg hm0', if_pos hm1']
            · have hm0' : ¬ (n - 3) % 3 = 0 := by omega
              have hm1' : ¬ (n - 3) % 3 = 1 := by omega
              rw [if_neg hm0, if_neg hm1, if_neg hm0', if_neg hm1']
        rw [hb_step, ← ih1, ← ih3, ← ih4, ha_n, ha_n3, hf_eq]
        push_cast
        ring
  have hn := key n
  simpa only [A047359, Nat.add_sub_cancel] using hn

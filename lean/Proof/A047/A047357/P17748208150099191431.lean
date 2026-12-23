import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^and(3, a(n-1))]` with `a(0)=0` -/
theorem A047357.P17748208150099191431.correct : A047357.P17748208150099191431.Spec := by
  have hf0 : A047357.P17748208150099191431.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℕ) (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (show (0 : ℕ) < ([0] : List ℕ).length by decide)
    simpa [A047357.P17748208150099191431.f1] using h
  have hfstep : ∀ k, 1 ≤ k → A047357.P17748208150099191431.f1 k = 2 ^ Nat.land 3 (A047357.P17748208150099191431.f1 (k - 1)) := by
    intro k hk
    have hstep := SequenceMachineLib.rec_of_le ([0] : List ℕ) (fun n f1 => 2 ^ Nat.land 3 (f1 (n - 1))) (show ([0] : List ℕ).length ≤ k by simpa using hk)
    have hlt : k - 1 < k := by omega
    simpa [A047357.P17748208150099191431.f1, hlt] using hstep
  have hf : ∀ k, A047357.P17748208150099191431.f1 k = if k = 0 then 0 else if k % 3 = 1 then 1 else if k % 3 = 2 then 2 else 4 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [hf0]
      · have hk1 : 1 ≤ k := by omega
        rw [hfstep k hk1, ih (k - 1) (by omega)]
        by_cases hmod1 : k % 3 = 1
        · have hmne1 : ¬ (k - 1) % 3 = 1 := by omega
          have hmne2 : ¬ (k - 1) % 3 = 2 := by omega
          by_cases hmzero : k - 1 = 0
          · simp [hk0, hmod1, hmzero, show Nat.land 3 0 = 0 by decide]
          · simp [hk0, hmod1, hmzero, hmne1, hmne2, show Nat.land 3 4 = 0 by decide]
        · by_cases hmod2 : k % 3 = 2
          · have hmeq : (k - 1) % 3 = 1 := by omega
            have hmne2 : ¬ (k - 1) % 3 = 2 := by omega
            have hmzero : k - 1 ≠ 0 := by omega
            simp [hk0, hmod1, hmod2, hmzero, hmeq, hmne2, show Nat.land 3 1 = 1 by decide]
          · have hmod0 : k % 3 = 0 := by omega
            have hmeq : (k - 1) % 3 = 2 := by omega
            have hmne1 : ¬ (k - 1) % 3 = 1 := by omega
            have hmzero : k - 1 ≠ 0 := by omega
            simp [hk0, hmod1, hmod2, hmod0, hmzero, hmne1, hmeq, show Nat.land 3 2 = 2 by decide]
  have hf1v : A047357.P17748208150099191431.f1 1 = 1 := by simp [hf]
  have hf2v : A047357.P17748208150099191431.f1 2 = 2 := by simp [hf]
  have hf3v : A047357.P17748208150099191431.f1 3 = 4 := by simp [hf]
  have hfper : ∀ n, 4 ≤ n → A047357.P17748208150099191431.f1 n = A047357.P17748208150099191431.f1 (n - 3) := by
    intro n hn
    rw [hf n, hf (n - 3)]
    have hmod : (n - 3) % 3 = n % 3 := by omega
    have hne1 : n ≠ 0 := by omega
    have hne2 : n - 3 ≠ 0 := by omega
    simp [hne1, hne2, hmod]
  have ha_step : ∀ m, 1 ≤ m → A047357.P17748208150099191431.a m = A047357.P17748208150099191431.a (m - 1) + A047357.P17748208150099191431.f1 m := by
    intro m hm
    have h1 : A047357.P17748208150099191431.a m = (∑ j ∈ Finset.range m, A047357.P17748208150099191431.f1 j) + A047357.P17748208150099191431.f1 m := by
      simp [A047357.P17748208150099191431.a, Finset.sum_range_succ]
    have h2 : A047357.P17748208150099191431.a (m - 1) = ∑ j ∈ Finset.range m, A047357.P17748208150099191431.f1 j := by
      have he : (m - 1) + 1 = m := by omega
      simp [A047357.P17748208150099191431.a, he]
    rw [h1, h2]
  have ha0 : A047357.P17748208150099191431.a 0 = 0 := by simp [A047357.P17748208150099191431.a, hf0]
  have ha1 : A047357.P17748208150099191431.a 1 = 1 := by simp [A047357.P17748208150099191431.a, hf0, hf1v, Finset.sum_range_succ]
  have ha2 : A047357.P17748208150099191431.a 2 = 3 := by simp [A047357.P17748208150099191431.a, hf0, hf1v, hf2v, Finset.sum_range_succ]
  have ha3v : A047357.P17748208150099191431.a 3 = 7 := by simp [A047357.P17748208150099191431.a, hf0, hf1v, hf2v, hf3v, Finset.sum_range_succ]
  have hb0 : A047357.P4875298562657142387.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 3, 7] : List ℤ).length by decide)
    simpa [A047357.P4875298562657142387.a] using h
  have hb1 : A047357.P4875298562657142387.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 3, 7] : List ℤ).length by decide)
    simpa [A047357.P4875298562657142387.a] using h
  have hb2 : A047357.P4875298562657142387.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 3, 7] : List ℤ).length by decide)
    simpa [A047357.P4875298562657142387.a] using h
  have hb3 : A047357.P4875298562657142387.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 3, 7] : List ℤ).length by decide)
    simpa [A047357.P4875298562657142387.a] using h
  have hb_step : ∀ n, 4 ≤ n → A047357.P4875298562657142387.a n = A047357.P4875298562657142387.a (n - 1) + A047357.P4875298562657142387.a (n - 3) - A047357.P4875298562657142387.a (n - 4) := by
    intro n hn
    have hstep := SequenceMachineLib.rec_of_le ([0, 1, 3, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 1, 3, 7] : List ℤ).length ≤ n by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047357.P4875298562657142387.a, h1, h3, h4] using hstep
  have hmain : ∀ n, (A047357.P17748208150099191431.a n : ℤ) = A047357.P4875298562657142387.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3v, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have hb := hb_step n hn4
        have ha := ha_step n (by omega)
        have ha3 : A047357.P17748208150099191431.a (n - 3) = A047357.P17748208150099191431.a (n - 4) + A047357.P17748208150099191431.f1 (n - 3) := by
          have h := ha_step (n - 3) (by omega)
          have he : n - 3 - 1 = n - 4 := by omega
          rwa [he] at h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hper := hfper n hn4
        have haZ : (A047357.P17748208150099191431.a n : ℤ) = (A047357.P17748208150099191431.a (n - 1) : ℤ) + (A047357.P17748208150099191431.f1 n : ℤ) := by exact_mod_cast ha
        have ha3Z : (A047357.P17748208150099191431.a (n - 3) : ℤ) = (A047357.P17748208150099191431.a (n - 4) : ℤ) + (A047357.P17748208150099191431.f1 (n - 3) : ℤ) := by exact_mod_cast ha3
        have hperZ : (A047357.P17748208150099191431.f1 n : ℤ) = (A047357.P17748208150099191431.f1 (n - 3) : ℤ) := by exact_mod_cast hper
        linarith
  intro n
  simp only [A047357, Nat.add_sub_cancel]
  exact hmain n

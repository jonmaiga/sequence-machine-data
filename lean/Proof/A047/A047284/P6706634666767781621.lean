import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=2, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047284.P6706634666767781621.correct : A047284.P6706634666767781621.Spec := by
  show ∀ n, (A047284.P6706634666767781621.a n : ℤ) = A047284 (n + 1)
  have hf0 : A047284.P6706634666767781621.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (0 : ℕ) < ([2, 1, 3, 3] : List ℕ).length by decide)
    simpa [A047284.P6706634666767781621.f1] using h
  have hf1 : A047284.P6706634666767781621.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (1 : ℕ) < ([2, 1, 3, 3] : List ℕ).length by decide)
    simpa [A047284.P6706634666767781621.f1] using h
  have hf2 : A047284.P6706634666767781621.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (2 : ℕ) < ([2, 1, 3, 3] : List ℕ).length by decide)
    simpa [A047284.P6706634666767781621.f1] using h
  have hf3 : A047284.P6706634666767781621.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 1, 3, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (3 : ℕ) < ([2, 1, 3, 3] : List ℕ).length by decide)
    simpa [A047284.P6706634666767781621.f1] using h
  have hB0 : A047284.P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [A047284.P9390719853575627462.a] using h
  have hB1 : A047284.P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [A047284.P9390719853575627462.a] using h
  have hB2 : A047284.P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [A047284.P9390719853575627462.a] using h
  have hB3 : A047284.P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [A047284.P9390719853575627462.a] using h
  have hf : ∀ k, A047284.P6706634666767781621.f1 k = if k = 0 then 2 else if k % 3 = 1 then 1 else 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hfk : A047284.P6706634666767781621.f1 k = Nat.land 3 (A047284.P6706634666767781621.f1 (k - 3)) := by
          have hstep := SequenceMachineLib.rec_of_le ([2, 1, 3, 3] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show ([2, 1, 3, 3] : List ℕ).length ≤ k by omega)
          have hlt : k - 3 < k := by omega
          simpa [A047284.P6706634666767781621.f1, hlt] using hstep
        have ihk := ih (k - 3) (by omega)
        rw [hfk, ihk]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        by_cases hkm : k % 3 = 1 <;> simp [hk0, hk30, hmod, hkm, show Nat.land 3 1 = 1 by decide, show Nat.land 3 3 = 3 by decide]
  have ha_succ : ∀ n, A047284.P6706634666767781621.a (n + 1) = A047284.P6706634666767781621.a n + A047284.P6706634666767781621.f1 (n + 1) := by
    intro n
    simp only [A047284.P6706634666767781621.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : A047284.P6706634666767781621.a 0 = 2 := by
    simp [A047284.P6706634666767781621.a, hf0]
  have ha1 : A047284.P6706634666767781621.a 1 = 3 := by
    simp [A047284.P6706634666767781621.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : A047284.P6706634666767781621.a 2 = 6 := by
    simp [A047284.P6706634666767781621.a, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3 : A047284.P6706634666767781621.a 3 = 9 := by
    simp [A047284.P6706634666767781621.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have main : ∀ n, (A047284.P6706634666767781621.a n : ℤ) = A047284.P9390719853575627462.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hB0, hB1, hB2, hB3]
      · have hn4 : 4 ≤ n := by omega
        have hBn : A047284.P9390719853575627462.a n = A047284.P9390719853575627462.a (n - 1) + A047284.P9390719853575627462.a (n - 3) - A047284.P9390719853575627462.a (n - 4) := by
          have hstep := SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([2, 3, 6, 9] : List ℤ).length ≤ n by omega)
          have h1 : n - 1 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          simpa [A047284.P9390719853575627462.a, h1, h3, h4] using hstep
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hf_eq : A047284.P6706634666767781621.f1 n = A047284.P6706634666767781621.f1 (n - 3) := by
          rw [hf n, hf (n - 3)]
          have hmod : (n - 3) % 3 = n % 3 := by omega
          have hn0 : n ≠ 0 := by omega
          have hn30 : n - 3 ≠ 0 := by omega
          by_cases hkm : n % 3 = 1 <;> simp [hn0, hn30, hmod, hkm]
        have hAn : (A047284.P6706634666767781621.a n : ℤ) = (A047284.P6706634666767781621.a (n - 1) : ℤ) + (A047284.P6706634666767781621.f1 n : ℤ) := by
          have h := ha_succ (n - 1)
          have heq : n - 1 + 1 = n := by omega
          rw [heq] at h
          exact_mod_cast h
        have hA3 : (A047284.P6706634666767781621.a (n - 3) : ℤ) = (A047284.P6706634666767781621.a (n - 4) : ℤ) + (A047284.P6706634666767781621.f1 (n - 3) : ℤ) := by
          have h := ha_succ (n - 4)
          have heq : n - 4 + 1 = n - 3 := by omega
          rw [heq] at h
          exact_mod_cast h
        have hf_eqZ : (A047284.P6706634666767781621.f1 n : ℤ) = (A047284.P6706634666767781621.f1 (n - 3) : ℤ) := by
          exact_mod_cast hf_eq
        rw [hBn, ← ih1, ← ih3, ← ih4]
        linarith
  intro n
  simp only [A047284, Nat.add_sub_cancel]
  exact main n

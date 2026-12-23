import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, a(n-3))]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=2` -/
theorem A047234.P2378238877740324170.correct : A047234.P2378238877740324170.Spec := by
  show ∀ n, (A047234.P2378238877740324170.a n : ℤ) = A047234 (n + 1)
  have hf0 : A047234.P2378238877740324170.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (0 : ℕ) < ([0, 1, 3, 2] : List ℕ).length by decide)
    simpa [A047234.P2378238877740324170.f1] using h
  have hf1 : A047234.P2378238877740324170.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (1 : ℕ) < ([0, 1, 3, 2] : List ℕ).length by decide)
    simpa [A047234.P2378238877740324170.f1] using h
  have hf2 : A047234.P2378238877740324170.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (2 : ℕ) < ([0, 1, 3, 2] : List ℕ).length by decide)
    simpa [A047234.P2378238877740324170.f1] using h
  have hf3 : A047234.P2378238877740324170.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show (3 : ℕ) < ([0, 1, 3, 2] : List ℕ).length by decide)
    simpa [A047234.P2378238877740324170.f1] using h
  have hf : ∀ k, A047234.P2378238877740324170.f1 k = if k % 3 = 1 then 1 else if k % 3 = 2 then 3 else if k = 0 then 0 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3]
      · have hfk : A047234.P2378238877740324170.f1 k = Nat.land 3 (A047234.P2378238877740324170.f1 (k - 3)) := by
          have hlen : ([0, 1, 3, 2] : List ℕ).length = 4 := rfl
          have hstep := SequenceMachineLib.rec_of_le ([0, 1, 3, 2] : List ℕ) (fun n f => Nat.land 3 (f (n - 3))) (show ([0, 1, 3, 2] : List ℕ).length ≤ k by omega)
          have hlt : k - 3 < k := by omega
          simpa [A047234.P2378238877740324170.f1, hlt] using hstep
        have ihk := ih (k - 3) (by omega)
        rw [hfk, ihk]
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        by_cases h1 : k % 3 = 1
        · simp [hmod, h1, hk0, hk30, show Nat.land 3 1 = 1 by decide]
        · by_cases h2 : k % 3 = 2
          · simp [hmod, h1, h2, hk0, hk30, show Nat.land 3 3 = 3 by decide]
          · have h0mod : k % 3 = 0 := by omega
            simp [hmod, h1, h2, hk0, hk30, h0mod, show Nat.land 3 2 = 2 by decide]
  have hfper : ∀ n, 4 ≤ n → A047234.P2378238877740324170.f1 n = A047234.P2378238877740324170.f1 (n - 3) := by
    intro n hn
    rw [hf n, hf (n - 3)]
    have hmod : (n - 3) % 3 = n % 3 := by omega
    have hn0 : n ≠ 0 := by omega
    have hn30 : n - 3 ≠ 0 := by omega
    by_cases h1 : n % 3 = 1
    · simp [hmod, h1, hn0, hn30]
    · by_cases h2 : n % 3 = 2
      · simp [hmod, h1, h2, hn0, hn30]
      · simp [hmod, h1, h2, hn0, hn30]
  have ha_succ_nat : ∀ n, A047234.P2378238877740324170.a (n + 1) = A047234.P2378238877740324170.a n + A047234.P2378238877740324170.f1 (n + 1) := by
    intro n
    simp [A047234.P2378238877740324170.a, Finset.sum_range_succ]
  have ha0 : A047234.P2378238877740324170.a 0 = 0 := by
    simp [A047234.P2378238877740324170.a, hf0]
  have ha1 : A047234.P2378238877740324170.a 1 = 1 := by
    simpa [ha0, hf1] using ha_succ_nat 0
  have ha2 : A047234.P2378238877740324170.a 2 = 4 := by
    simpa [ha1, hf2] using ha_succ_nat 1
  have ha3 : A047234.P2378238877740324170.a 3 = 6 := by
    simpa [ha2, hf3] using ha_succ_nat 2
  have hb0 : A047234.P14533108991925136628.a 0 = (0 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb1 : A047234.P14533108991925136628.a 1 = (1 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb2 : A047234.P14533108991925136628.a 2 = (4 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb3 : A047234.P14533108991925136628.a 3 = (6 : ℤ) := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 4, 6] : List ℤ).length by decide)
    simpa [A047234.P14533108991925136628.a] using h
  have hb_rec : ∀ n, 4 ≤ n → A047234.P14533108991925136628.a n = A047234.P14533108991925136628.a (n - 1) + A047234.P14533108991925136628.a (n - 3) - A047234.P14533108991925136628.a (n - 4) := by
    intro n hn
    have hlen : ([0, 1, 4, 6] : List ℤ).length = 4 := rfl
    have hstep := SequenceMachineLib.rec_of_le ([0, 1, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 1, 4, 6] : List ℤ).length ≤ n by omega)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047234.P14533108991925136628.a, h1, h3, h4] using hstep
  have key : ∀ n, (A047234.P2378238877740324170.a n : ℤ) = A047234.P14533108991925136628.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hbn := hb_rec n hn4
        rw [hbn, ← ih1, ← ih3, ← ih4]
        have hn1 : A047234.P2378238877740324170.a n = A047234.P2378238877740324170.a (n - 1) + A047234.P2378238877740324170.f1 n := by
          have h := ha_succ_nat (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have hn3 : A047234.P2378238877740324170.a (n - 3) = A047234.P2378238877740324170.a (n - 4) + A047234.P2378238877740324170.f1 (n - 3) := by
          have h := ha_succ_nat (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rw [e] at h
          exact h
        have e1 : (A047234.P2378238877740324170.a n : ℤ) = (A047234.P2378238877740324170.a (n - 1) : ℤ) + (A047234.P2378238877740324170.f1 n : ℤ) := by
          exact_mod_cast hn1
        have e3 : (A047234.P2378238877740324170.a (n - 3) : ℤ) = (A047234.P2378238877740324170.a (n - 4) : ℤ) + (A047234.P2378238877740324170.f1 (n - 3) : ℤ) := by
          exact_mod_cast hn3
        have hpz : (A047234.P2378238877740324170.f1 n : ℤ) = (A047234.P2378238877740324170.f1 (n - 3) : ℤ) := by
          exact_mod_cast hfper n hn4
        linarith
  intro n
  simp only [A047234, Nat.add_sub_cancel]
  exact key n

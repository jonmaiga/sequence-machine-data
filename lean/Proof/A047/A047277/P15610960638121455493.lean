import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^and(3, a(n-1))]` with `a(0)=0, a(1)=2` -/
theorem A047277.P15610960638121455493.correct : A047277.P15610960638121455493.Spec := by
  have hf0 : A047277.P15610960638121455493.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ) (fun n f => 2 ^ Nat.land 3 (f (n - 1))) (show (0 : ℕ) < ([0, 2] : List ℕ).length by decide)
    simpa [A047277.P15610960638121455493.f1] using h
  have hf1 : A047277.P15610960638121455493.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2] : List ℕ) (fun n f => 2 ^ Nat.land 3 (f (n - 1))) (show (1 : ℕ) < ([0, 2] : List ℕ).length by decide)
    simpa [A047277.P15610960638121455493.f1] using h
  have hb0 : A047277.P1341365108916588062.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb1 : A047277.P1341365108916588062.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb2 : A047277.P1341365108916588062.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hb3 : A047277.P1341365108916588062.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)
    simpa [A047277.P1341365108916588062.a] using h
  have hfrec : ∀ k, 2 ≤ k → A047277.P15610960638121455493.f1 k = 2 ^ Nat.land 3 (A047277.P15610960638121455493.f1 (k - 1)) := by
    intro k hk
    have hstep := SequenceMachineLib.rec_of_le ([0, 2] : List ℕ) (fun n f => 2 ^ Nat.land 3 (f (n - 1))) (show ([0, 2] : List ℕ).length ≤ k by omega)
    have hlt : k - 1 < k := by omega
    simpa [A047277.P15610960638121455493.f1, hlt] using hstep
  have hf : ∀ k, A047277.P15610960638121455493.f1 k = if k = 0 then 0 else if k % 3 = 1 then 2 else if k % 3 = 2 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;> simp [hf0, hf1]
      · have hk2 : 2 ≤ k := by omega
        rw [hfrec k hk2, ih (k - 1) (by omega)]
        have hmodcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
          have hlt := Nat.mod_lt k (show 0 < 3 by norm_num)
          omega
        rcases hmodcases with hkm | hkm | hkm
        · have hpmod : (k - 1) % 3 = 2 := by omega
          have hpne : k - 1 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [hpmod, hpne, hkne, hkm, show Nat.land 3 2 = 2 by decide, show Nat.land 3 4 = 0 by decide, show Nat.land 3 1 = 1 by decide]
        · have hpmod : (k - 1) % 3 = 0 := by omega
          have hpne : k - 1 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [hpmod, hpne, hkne, hkm, show Nat.land 3 2 = 2 by decide, show Nat.land 3 4 = 0 by decide, show Nat.land 3 1 = 1 by decide]
        · have hpmod : (k - 1) % 3 = 1 := by omega
          have hpne : k - 1 ≠ 0 := by omega
          have hkne : k ≠ 0 := by omega
          simp [hpmod, hpne, hkne, hkm, show Nat.land 3 2 = 2 by decide, show Nat.land 3 4 = 0 by decide, show Nat.land 3 1 = 1 by decide]
  have hf2v : A047277.P15610960638121455493.f1 2 = 4 := by simp [hf 2]
  have hf3v : A047277.P15610960638121455493.f1 3 = 1 := by simp [hf 3]
  have ha0 : A047277.P15610960638121455493.a 0 = 0 := by
    simp [A047277.P15610960638121455493.a, hf0]
  have ha1 : A047277.P15610960638121455493.a 1 = 2 := by
    simp [A047277.P15610960638121455493.a, Finset.sum_range_succ, hf0, hf1]
  have ha2 : A047277.P15610960638121455493.a 2 = 6 := by
    simp [A047277.P15610960638121455493.a, Finset.sum_range_succ, hf0, hf1, hf2v]
  have ha3 : A047277.P15610960638121455493.a 3 = 7 := by
    simp [A047277.P15610960638121455493.a, Finset.sum_range_succ, hf0, hf1, hf2v, hf3v]
  have ha_step : ∀ m, 1 ≤ m → A047277.P15610960638121455493.a m = A047277.P15610960638121455493.a (m - 1) + A047277.P15610960638121455493.f1 m := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [A047277.P15610960638121455493.a, Finset.sum_range_succ]
  have hbrec : ∀ n, 4 ≤ n → A047277.P1341365108916588062.a n = A047277.P1341365108916588062.a (n - 1) + A047277.P1341365108916588062.a (n - 3) - A047277.P1341365108916588062.a (n - 4) := by
    intro n hn
    have hstep := SequenceMachineLib.rec_of_le ([0, 2, 6, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 2, 6, 7] : List ℤ).length ≤ n by omega)
    simpa [A047277.P1341365108916588062.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using hstep
  have hper : ∀ n, 4 ≤ n → A047277.P15610960638121455493.f1 n = A047277.P15610960638121455493.f1 (n - 3) := by
    intro n hn
    rw [hf n, hf (n - 3)]
    have hmod : (n - 3) % 3 = n % 3 := by omega
    have h1 : n ≠ 0 := by omega
    have h2 : n - 3 ≠ 0 := by omega
    simp [h1, h2, hmod]
  have key : ∀ n, (A047277.P15610960638121455493.a n : ℤ) = A047277.P1341365108916588062.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ha_n : A047277.P15610960638121455493.a n = A047277.P15610960638121455493.a (n - 1) + A047277.P15610960638121455493.f1 n := ha_step n (by omega)
        have ha_n3 : A047277.P15610960638121455493.a (n - 3) = A047277.P15610960638121455493.a (n - 4) + A047277.P15610960638121455493.f1 (n - 3) := by
          have h := ha_step (n - 3) (by omega)
          have hidx : n - 3 - 1 = n - 4 := by omega
          rw [hidx] at h
          exact h
        rw [hbrec n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        have ha_nz : (A047277.P15610960638121455493.a n : ℤ) = (A047277.P15610960638121455493.a (n - 1) : ℤ) + (A047277.P15610960638121455493.f1 n : ℤ) := by exact_mod_cast ha_n
        have ha_n3z : (A047277.P15610960638121455493.a (n - 3) : ℤ) = (A047277.P15610960638121455493.a (n - 4) : ℤ) + (A047277.P15610960638121455493.f1 (n - 3) : ℤ) := by exact_mod_cast ha_n3
        have hperz : (A047277.P15610960638121455493.f1 n : ℤ) = (A047277.P15610960638121455493.f1 (n - 3) : ℤ) := by exact_mod_cast hper n hn4
        linarith
  intro n
  simp only [A047277, Nat.add_sub_cancel]
  exact key n

import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(4, a(n-3))]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=1` -/
theorem A047258.P13293433003384116228.correct : A047258.P13293433003384116228.Spec := by
  intro n
  have hf0 : P13293433003384116228.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (0 : ℕ) < ([0, 4, 1, 1] : List ℕ).length by decide)
    simpa [P13293433003384116228.f1] using h
  have hf1 : P13293433003384116228.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (1 : ℕ) < ([0, 4, 1, 1] : List ℕ).length by decide)
    simpa [P13293433003384116228.f1] using h
  have hf2 : P13293433003384116228.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (2 : ℕ) < ([0, 4, 1, 1] : List ℕ).length by decide)
    simpa [P13293433003384116228.f1] using h
  have hf3 : P13293433003384116228.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show (3 : ℕ) < ([0, 4, 1, 1] : List ℕ).length by decide)
    simpa [P13293433003384116228.f1] using h
  have hb0 : P9073791806533743364.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb1 : P9073791806533743364.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb2 : P9073791806533743364.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb3 : P9073791806533743364.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hFstep : ∀ k, 4 ≤ k → P13293433003384116228.f1 k =
      Nat.gcd 4 (P13293433003384116228.f1 (k - 3)) := by
    intro k hk
    have hlt : k - 3 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 4, 1, 1] : List ℕ)
      (fun n f1 => Nat.gcd 4 (f1 (n - 3)))
      (show ([0, 4, 1, 1] : List ℕ).length ≤ k by
        simp only [List.length_cons, List.length_nil]; omega)
    simpa [hlt, P13293433003384116228.f1] using h
  have hBstep : ∀ k, 4 ≤ k → P9073791806533743364.a k =
      P9073791806533743364.a (k - 1) + P9073791806533743364.a (k - 3) -
        P9073791806533743364.a (k - 4) := by
    intro k hk
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 4, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show ([0, 4, 5, 6] : List ℤ).length ≤ k by
        simp only [List.length_cons, List.length_nil]; omega)
    simpa [h1, h3, h4, P9073791806533743364.a] using h
  have hf_val : ∀ k, 1 ≤ k → (P13293433003384116228.f1 k = 1 ∨
      P13293433003384116228.f1 k = 4) ∧
      Nat.gcd 4 (P13293433003384116228.f1 k) = P13293433003384116228.f1 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1
      by_cases hk : k < 4
      · interval_cases k <;> simp only [hf1, hf2, hf3] <;> decide
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega) (by omega)
        rw [hFstep k hk4, ih'.2]
        exact ih'
  have hper : ∀ k, 4 ≤ k → P13293433003384116228.f1 k =
      P13293433003384116228.f1 (k - 3) := by
    intro k hk
    rw [hFstep k hk, (hf_val (k - 3) (by omega)).2]
  have hA_succ : ∀ m, P13293433003384116228.a (m + 1) =
      P13293433003384116228.a m + P13293433003384116228.f1 (m + 1) := by
    intro m
    simp [P13293433003384116228.a, Finset.sum_range_succ]
  have hmain : ∀ m, (P13293433003384116228.a m : ℤ) =
      P9073791806533743364.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m <;>
          simp [P13293433003384116228.a, Finset.sum_range_succ,
            hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        have hb := hBstep m hm4
        have hFn := hper m hm4
        have hFnz : (P13293433003384116228.f1 m : ℤ) =
            (P13293433003384116228.f1 (m - 3) : ℤ) := by
          exact_mod_cast hFn
        have hsum_m : (P13293433003384116228.a m : ℤ) =
            (P13293433003384116228.a (m - 1) : ℤ) +
              (P13293433003384116228.f1 m : ℤ) := by
          have h := hA_succ (m - 1)
          have e : m - 1 + 1 = m := by omega
          rw [e] at h
          exact_mod_cast h
        have hsum_m3 : (P13293433003384116228.a (m - 3) : ℤ) =
            (P13293433003384116228.a (m - 4) : ℤ) +
              (P13293433003384116228.f1 (m - 3) : ℤ) := by
          have h := hA_succ (m - 4)
          have e : m - 4 + 1 = m - 3 := by omega
          rw [e] at h
          exact_mod_cast h
        linarith [hsum_m, hsum_m3, ih1, ih3, ih4, hb, hFnz]
  simpa [A047258] using hmain n

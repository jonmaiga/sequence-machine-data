import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1` -/
theorem A047246.P9125335471680232144.correct : A047246.P9125335471680232144.Spec := by
  intro n
  have hf : ∀ k, P9125335471680232144.f1 k =
      if k = 0 then 0 else if k % 4 = 0 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hklt : k < 4
      · by_cases hk0 : k = 0
        · subst hk0
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1] : List ℕ)
            (fun n f1 => Nat.gcd 3 (f1 (n - 4)))
            (show (0 : ℕ) < ([0, 1, 1, 1] : List ℕ).length by decide)
          simpa [P9125335471680232144.f1] using h
        · by_cases hk1 : k = 1
          · subst hk1
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1] : List ℕ)
              (fun n f1 => Nat.gcd 3 (f1 (n - 4)))
              (show (1 : ℕ) < ([0, 1, 1, 1] : List ℕ).length by decide)
            simpa [P9125335471680232144.f1] using h
          · by_cases hk2 : k = 2
            · subst hk2
              have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1] : List ℕ)
                (fun n f1 => Nat.gcd 3 (f1 (n - 4)))
                (show (2 : ℕ) < ([0, 1, 1, 1] : List ℕ).length by decide)
              simpa [P9125335471680232144.f1] using h
            · have hk3 : k = 3 := by omega
              subst hk3
              have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1] : List ℕ)
                (fun n f1 => Nat.gcd 3 (f1 (n - 4)))
                (show (3 : ℕ) < ([0, 1, 1, 1] : List ℕ).length by decide)
              simpa [P9125335471680232144.f1] using h
      · have hk4 : 4 ≤ k := by omega
        have hstep : P9125335471680232144.f1 k =
            Nat.gcd 3 (P9125335471680232144.f1 (k - 4)) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 1] : List ℕ)
            (fun n f1 => Nat.gcd 3 (f1 (n - 4)))
            (show ([0, 1, 1, 1] : List ℕ).length ≤ k by simpa using hk4)
          have hlt : k - 4 < k := by omega
          simpa [hlt, P9125335471680232144.f1] using h
        have hprev := ih (k - 4) (by omega)
        have hmod : (k - 4) % 4 = k % 4 := by omega
        have hkne0 : k ≠ 0 := by omega
        rw [hstep, hprev]
        by_cases hkm4 : k - 4 = 0
        · have hkmod : k % 4 = 0 := by omega
          rw [if_pos hkm4, if_neg hkne0, if_pos hkmod]
          decide
        · by_cases hkmod : k % 4 = 0
          · have hmod0 : (k - 4) % 4 = 0 := by omega
            rw [if_neg hkm4, if_pos hmod0, if_neg hkne0, if_pos hkmod]
            decide
          · have hmod0 : (k - 4) % 4 ≠ 0 := by omega
            rw [if_neg hkm4, if_neg hmod0, if_neg hkne0, if_neg hkmod]
            decide
  have hb : ∀ m, A047246.P8842605921146798613.a m = m + 2 * (m / 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hmlt : m < 4
      · by_cases hm0 : m = 0
        · subst hm0
          have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
            (fun n a => a (n - 4) + 6)
            (show (0 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
          simpa [A047246.P8842605921146798613.a] using h
        · by_cases hm1 : m = 1
          · subst hm1
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
              (fun n a => a (n - 4) + 6)
              (show (1 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
            simpa [A047246.P8842605921146798613.a] using h
          · by_cases hm2 : m = 2
            · subst hm2
              have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
                (fun n a => a (n - 4) + 6)
                (show (2 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
              simpa [A047246.P8842605921146798613.a] using h
            · have hm3 : m = 3 := by omega
              subst hm3
              have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ)
                (fun n a => a (n - 4) + 6)
                (show (3 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
              simpa [A047246.P8842605921146798613.a] using h
      · have hm4 : 4 ≤ m := by omega
        have hstep : A047246.P8842605921146798613.a m =
            A047246.P8842605921146798613.a (m - 4) + 6 := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3] : List ℕ)
            (fun n a => a (n - 4) + 6)
            (show ([0, 1, 2, 3] : List ℕ).length ≤ m by simpa using hm4)
          have hlt : m - 4 < m := by omega
          simpa [hlt, A047246.P8842605921146798613.a] using h
        have hprev := ih (m - 4) (by omega)
        rw [hstep, hprev]
        omega
  have ha : ∀ n, P9125335471680232144.a n = n + 2 * (n / 4) := by
    intro n
    induction n with
    | zero =>
      simp [P9125335471680232144.a, Finset.sum_range_succ, hf]
    | succ n ih =>
      have hsum : P9125335471680232144.a (n + 1) =
          P9125335471680232144.a n + P9125335471680232144.f1 (n + 1) := by
        simp [P9125335471680232144.a, Finset.sum_range_succ]
      have hfn : P9125335471680232144.f1 (n + 1) =
          if (n + 1) % 4 = 0 then 3 else 1 := by
        have h := hf (n + 1)
        rwa [if_neg (show n + 1 ≠ 0 by omega)] at h
      by_cases hmod : (n + 1) % 4 = 0
      · have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
        rw [hsum, ih, hfn, if_pos hmod, hdiv]
        omega
      · have hdiv : (n + 1) / 4 = n / 4 := by omega
        rw [hsum, ih, hfn, if_neg hmod, hdiv]
        omega
  rw [ha n]
  simp only [A047246, Nat.add_sub_cancel]
  rw [hb n]

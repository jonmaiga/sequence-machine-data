import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(3*n+2, -2)` -/
theorem A047235.P158585134545027648.correct : A047235.P158585134545027648.Spec := by
  unfold P158585134545027648.Spec
  intro n
  have h1zero : Nat.testBit 1 0 = true := by decide
  have h1succ : ∀ i : ℕ, Nat.testBit 1 (i + 1) = false := by
    intro i
    rw [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 by omega]
    simp
  have hz : ∀ a : ℕ, Nat.testBit (2 * a) 0 = false := by
    intro a
    have hmod : (a * 2) % 2 = 0 := by omega
    rw [show 2 * a = a * 2 by ring]
    simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, hmod]
  have hRsucc : ∀ a i : ℕ, Nat.testBit (2 * a) (i + 1) = Nat.testBit a i := by
    intro a i
    rw [Nat.testBit_succ, show (2 * a) / 2 = a by omega]
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((2 * (m / 2) : ℕ) : ℤ) := by
    intro m
    show Int.land (Int.ofNat m) (-2) = Int.ofNat (2 * (m / 2))
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl]
    simp only [Int.land]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_ldiff, h1zero, hz (m / 2)]
      simp
    | succ i =>
      rw [Nat.testBit_ldiff, h1succ i, hRsucc (m / 2) i, Nat.testBit_succ]
      simp
  have key : ∀ n : ℕ, P5560758299185322021.a n =
      Int.land (((3 * n + 2 : ℕ) : ℤ)) (-2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        have h0 : P5560758299185322021.a 0 = 2 := by
          simp only [P5560758299185322021.a]
          exact SequenceMachineLib.rec_of_lt _ _ (by decide)
        rw [h0, hland]
        norm_num
      | succ n =>
        have hstep : P5560758299185322021.a (n + 1) =
            (6 * ((n + 1 : ℕ) : ℤ)) - P5560758299185322021.a n := by
          simp only [P5560758299185322021.a]
          rw [SequenceMachineLib.rec_of_le [2] _ (Nat.succ_le_succ (Nat.zero_le n))]
          simp
        rw [hstep, ih n (Nat.lt_succ_self n), hland, hland]
        by_cases hn : n % 2 = 0
        · have hq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by
            have hnat : n = 2 * (n / 2) := by omega
            exact_mod_cast hnat
          have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
            simp only [Nat.cast_add, Nat.cast_one]
          have hd1' : ((2 * ((3 * n + 2) / 2) : ℕ) : ℤ) =
              6 * ((n / 2 : ℕ) : ℤ) + 2 := by
            have hnat : 2 * ((3 * n + 2) / 2) = 6 * (n / 2) + 2 := by omega
            exact_mod_cast hnat
          have hd2' : ((2 * ((3 * (n + 1) + 2) / 2) : ℕ) : ℤ) =
              6 * ((n / 2 : ℕ) : ℤ) + 4 := by
            have hnat : 2 * ((3 * (n + 1) + 2) / 2) = 6 * (n / 2) + 4 := by omega
            exact_mod_cast hnat
          omega
        · have hq : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by
            have hnat : n = 2 * (n / 2) + 1 := by omega
            exact_mod_cast hnat
          have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by
            simp only [Nat.cast_add, Nat.cast_one]
          have hd1' : ((2 * ((3 * n + 2) / 2) : ℕ) : ℤ) =
              6 * ((n / 2 : ℕ) : ℤ) + 4 := by
            have hnat : 2 * ((3 * n + 2) / 2) = 6 * (n / 2) + 4 := by omega
            exact_mod_cast hnat
          have hd2' : ((2 * ((3 * (n + 1) + 2) / 2) : ℕ) : ℤ) =
              6 * ((n / 2 : ℕ) : ℤ) + 8 := by
            have hnat : 2 * ((3 * (n + 1) + 2) / 2) = 6 * (n / 2) + 8 := by omega
            exact_mod_cast hnat
          omega
  simp only [P158585134545027648.a, A047235, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [key n]
  simp

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, lcm(7, 5-n)]` -/
theorem A047303.P5179491737736621046.correct : A047303.P5179491737736621046.Spec := by
  intro n
  have hp : ∀ j, P5179491737736621046.f1 j < P5179491737736621046.f2 j ↔ j % 7 ≠ 5 := by
    intro j
    have e1 : P5179491737736621046.f1 j = j := by
      simp [P5179491737736621046.f1]
    have e2 : P5179491737736621046.f2 j =
        Nat.lcm 7 (Int.natAbs (5 - (j : ℤ))) := by
      first
        | rfl
        | simp [P5179491737736621046.f2, Int.lcm]
    have key : ∀ x : ℕ, x ≠ 0 → ¬ 7 ∣ x → Nat.lcm 7 x = 7 * x := by
      intro x _hx0 hxdvd
      have hgcd : Nat.gcd 7 x = 1 := by
        have hdvd : Nat.gcd 7 x ∣ 7 := Nat.gcd_dvd_left 7 x
        rcases (Nat.dvd_prime (show Nat.Prime 7 by norm_num)).mp hdvd with h | h
        · exact h
        · exfalso
          apply hxdvd
          rw [← h]
          exact Nat.gcd_dvd_right 7 x
      have hmul := Nat.gcd_mul_lcm 7 x
      rw [hgcd, one_mul] at hmul
      exact hmul
    rw [e1, e2]
    by_cases hj : 5 ≤ j
    · have hx : Int.natAbs (5 - (j : ℤ)) = j - 5 := by
        have h1 : (5 - (j : ℤ)) = -(((j - 5 : ℕ)) : ℤ) := by
          rw [Nat.cast_sub hj]
          push_cast
          ring
        rw [h1]
        simp
      rw [hx]
      by_cases hm : j % 7 = 5
      · have hdvd : 7 ∣ j - 5 := by omega
        have hlcm : Nat.lcm 7 (j - 5) = j - 5 :=
          Nat.dvd_antisymm (Nat.lcm_dvd hdvd (dvd_refl _)) (Nat.dvd_lcm_right _ _)
        rw [hlcm]
        constructor <;> intro h <;> omega
      · have hndvd : ¬ 7 ∣ j - 5 := by omega
        have hlcm : Nat.lcm 7 (j - 5) = 7 * (j - 5) := key _ (by omega) hndvd
        rw [hlcm]
        constructor <;> intro h <;> omega
    · have hjle : j ≤ 5 := by omega
      have hx : Int.natAbs (5 - (j : ℤ)) = 5 - j := by
        have h1 : (5 - (j : ℤ)) = (((5 - j : ℕ)) : ℤ) := by
          rw [Nat.cast_sub hjle]
          push_cast
          ring
        rw [h1]
        simp
      rw [hx]
      have hndvd : ¬ 7 ∣ 5 - j := by omega
      have hlcm : Nat.lcm 7 (5 - j) = 7 * (5 - j) := key _ (by omega) hndvd
      rw [hlcm]
      constructor <;> intro h <;> omega
  have hp_inf : {x | P5179491737736621046.f1 x < P5179491737736621046.f2 x}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 7 * n)
    · intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    · intro a
      show P5179491737736621046.f1 (7 * a) < P5179491737736621046.f2 (7 * a)
      rw [hp (7 * a)]
      omega
  have hcount : ∀ m, Nat.count (fun j => P5179491737736621046.f1 j < P5179491737736621046.f2 j) m =
      m - (m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ]
      by_cases hm : m % 7 = 5
      · have hpm : ¬ P5179491737736621046.f1 m < P5179491737736621046.f2 m := by
          rw [hp m]
          omega
        rw [if_neg hpm, ih]
        omega
      · have hpm : P5179491737736621046.f1 m < P5179491737736621046.f2 m :=
          (hp m).mpr hm
        rw [if_pos hpm, ih]
        omega
  have hstep : ∀ n, 7 ≤ n → P14416991591289247689.a n =
      P14416991591289247689.a (n - 1) + P14416991591289247689.a (n - 6) -
        P14416991591289247689.a (n - 7) := by
    intro n hn7
    have h1 : n - 1 < n := by omega
    have h2 : n - 6 < n := by omega
    have h3 : n - 7 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 6) - a (n - 7))
      (show ([0, 1, 2, 3, 4, 6, 7] : List ℤ).length ≤ n by simpa using hn7)
    simp only [] at h
    rw [if_pos h1, if_pos h2, if_pos h3] at h
    exact h
  have hb : ∀ n, P14416991591289247689.a n = ((n + (n + 1) / 6 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 7
    · interval_cases n <;> norm_num [P14416991591289247689.a, SequenceMachineLib.rec_of_lt]
    · have hn7 : 7 ≤ n := by omega
      rw [hstep n hn7, ih (n - 1) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega)]
      have hnat : n + (n + 1) / 6 + ((n - 7) + ((n - 7) + 1) / 6) =
          ((n - 1) + ((n - 1) + 1) / 6) + ((n - 6) + ((n - 6) + 1) / 6) := by omega
      omega
  have hg_pred : P5179491737736621046.f1 (n + (n + 1) / 6) <
      P5179491737736621046.f2 (n + (n + 1) / 6) := by
    rw [hp]
    omega
  have hg_count : Nat.count (fun j => P5179491737736621046.f1 j < P5179491737736621046.f2 j)
      (n + (n + 1) / 6) = n := by
    rw [hcount]
    omega
  have hnth_count : Nat.nth (fun j => P5179491737736621046.f1 j < P5179491737736621046.f2 j)
      (Nat.count (fun j => P5179491737736621046.f1 j < P5179491737736621046.f2 j)
        (n + (n + 1) / 6)) = n + (n + 1) / 6 := by
    apply Nat.nth_count <;> assumption
  rw [hg_count] at hnth_count
  have ha : P5179491737736621046.a n = n + (n + 1) / 6 := by
    have hna : P5179491737736621046.a n =
        Nat.nth (fun j => P5179491737736621046.f1 j < P5179491737736621046.f2 j) n := by
      simp only [P5179491737736621046.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
    rw [hna, hnth_count]
  rw [ha]
  simp only [A047303, Nat.add_sub_cancel]
  rw [hb n]

import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, ∑[n])]-3` -/
theorem A047347.P3000468933642304305.correct : A047347.P3000468933642304305.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P3000468933642304305.f2 j = j := by
    intro j
    simp [P3000468933642304305.f2]
  have hgcd : ∀ s t : ℕ, Nat.gcd 3 (s + 3 * t) = Nat.gcd 3 s := by
    intro s t
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd_iff.mpr
      constructor
      · exact Nat.gcd_dvd_left 3 (s + 3 * t)
      · have h2 : Nat.gcd 3 (s + 3 * t) ∣ s + 3 * t := Nat.gcd_dvd_right 3 (s + 3 * t)
        have ht : Nat.gcd 3 (s + 3 * t) ∣ 3 * t :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left 3 (s + 3 * t)) t
        have hsub : Nat.gcd 3 (s + 3 * t) ∣ (s + 3 * t) - 3 * t := by
          apply Nat.dvd_sub <;> first | exact h2 | exact ht | omega
        simpa using hsub
    · apply Nat.dvd_gcd_iff.mpr
      constructor
      · exact Nat.gcd_dvd_left 3 s
      · apply dvd_add
        · exact Nat.gcd_dvd_right 3 s
        · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left 3 s) t
  have hf1per : ∀ k : ℕ, P3000468933642304305.f1 (k + 3) = P3000468933642304305.f1 k := by
    intro k
    have hsum_eq : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P3000468933642304305.f2 j) =
        ∑ j ∈ Finset.range (m + 1), j := by
      intro m
      apply Finset.sum_congr rfl
      intro j _
      exact hf2 j
    have h3 : (∑ j ∈ Finset.range (k + 3 + 1), P3000468933642304305.f2 j) =
        (∑ j ∈ Finset.range (k + 1), P3000468933642304305.f2 j) + 3 * (k + 2) := by
      have hk : k + 3 + 1 = (k + 1) + 1 + 1 + 1 := by ring
      rw [hsum_eq (k + 3), hsum_eq k, hk, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
    simp only [P3000468933642304305.f1, SequenceMachineLib.memo_apply]
    rw [h3]
    exact hgcd _ _
  have hL : ∀ m : ℕ, P3000468933642304305.a m =
      ((∑ j ∈ Finset.range (m + 1), P3000468933642304305.f1 j : ℕ) : ℤ) - 3 := by
    intro m
    simp [P3000468933642304305.a]
  have hbrec : ∀ m : ℕ, 4 ≤ m →
      A047347.P7840429224213069562.a m =
        A047347.P7840429224213069562.a (m - 1) + A047347.P7840429224213069562.a (m - 3) -
          A047347.P7840429224213069562.a (m - 4) := by
    intro m hm
    have hlen : ([0, 1, 4, 7] : List ℤ).length ≤ m := by simpa using hm
    simp only [A047347.P7840429224213069562.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp [h1, h3, h4]
  have hb0 : A047347.P7840429224213069562.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 1, 4, 7] : List ℤ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047347.P7840429224213069562.a] using h
  have hb1 : A047347.P7840429224213069562.a 1 = 1 := by
    have hlt : (1 : ℕ) < ([0, 1, 4, 7] : List ℤ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047347.P7840429224213069562.a] using h
  have hb2 : A047347.P7840429224213069562.a 2 = 4 := by
    have hlt : (2 : ℕ) < ([0, 1, 4, 7] : List ℤ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047347.P7840429224213069562.a] using h
  have hb3 : A047347.P7840429224213069562.a 3 = 7 := by
    have hlt : (3 : ℕ) < ([0, 1, 4, 7] : List ℤ).length := by decide
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlt
    simpa [A047347.P7840429224213069562.a] using h
  have ha0 : P3000468933642304305.a 0 = 0 := by
    norm_num [P3000468933642304305.a, P3000468933642304305.f1, P3000468933642304305.f2,
      Finset.sum_range_succ]
  have ha1 : P3000468933642304305.a 1 = 1 := by
    norm_num [P3000468933642304305.a, P3000468933642304305.f1, P3000468933642304305.f2,
      Finset.sum_range_succ]
  have ha2 : P3000468933642304305.a 2 = 4 := by
    norm_num [P3000468933642304305.a, P3000468933642304305.f1, P3000468933642304305.f2,
      Finset.sum_range_succ]
  have ha3 : P3000468933642304305.a 3 = 7 := by
    norm_num [P3000468933642304305.a, P3000468933642304305.f1, P3000468933642304305.f2,
      Finset.sum_range_succ]
  have key : ∀ m : ℕ, P3000468933642304305.a m = A047347.P7840429224213069562.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [ha0, hb0]
        · rw [ha1, hb1]
        · rw [ha2, hb2]
        · rw [ha3, hb3]
      · have hm4 : 4 ≤ m := by omega
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        rw [hbrec m hm4, ← ih1, ← ih3, ← ih4, hL m, hL (m - 1), hL (m - 3), hL (m - 4)]
        have e1n : (∑ j ∈ Finset.range (m + 1), P3000468933642304305.f1 j) =
            (∑ j ∈ Finset.range ((m - 1) + 1), P3000468933642304305.f1 j) +
              P3000468933642304305.f1 m := by
          have hidx : (m - 1) + 1 = m := by omega
          rw [hidx, Finset.sum_range_succ]
        have e2n : (∑ j ∈ Finset.range ((m - 3) + 1), P3000468933642304305.f1 j) =
            (∑ j ∈ Finset.range ((m - 4) + 1), P3000468933642304305.f1 j) +
              P3000468933642304305.f1 (m - 3) := by
          have hidx : (m - 3) + 1 = ((m - 4) + 1) + 1 := by omega
          rw [hidx, Finset.sum_range_succ]
          have hidx2 : (m - 4) + 1 = m - 3 := by omega
          rw [hidx2]
        have e1z : ((∑ j ∈ Finset.range (m + 1), P3000468933642304305.f1 j : ℕ) : ℤ) =
            ((∑ j ∈ Finset.range ((m - 1) + 1), P3000468933642304305.f1 j : ℕ) : ℤ) +
              (P3000468933642304305.f1 m : ℤ) := by
          exact_mod_cast e1n
        have e2z : ((∑ j ∈ Finset.range ((m - 3) + 1), P3000468933642304305.f1 j : ℕ) : ℤ) =
            ((∑ j ∈ Finset.range ((m - 4) + 1), P3000468933642304305.f1 j : ℕ) : ℤ) +
              (P3000468933642304305.f1 (m - 3) : ℤ) := by
          exact_mod_cast e2n
        have hperz : (P3000468933642304305.f1 m : ℤ) =
            (P3000468933642304305.f1 (m - 3) : ℤ) := by
          have hp := hf1per (m - 3)
          have hm3eq : m - 3 + 3 = m := by omega
          rw [hm3eq] at hp
          exact_mod_cast hp
        linarith [e1z, e2z, hperz]
  have htarget : ∀ m : ℕ, A047347 (m + 1) = A047347.P7840429224213069562.a m := by
    intro m
    simp [A047347]
  rw [htarget]
  exact key n

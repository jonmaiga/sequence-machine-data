import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(1/gcd(3, n)+2*n)` -/
theorem A047271.P10332221359021159525.correct : A047271.P10332221359021159525.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hb0 : A047271.P4758711387469422698.a 0 = 0 := by
    simp only [A047271.P4758711387469422698.a]
    exact SequenceMachineLib.rec_of_lt [0, 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb1 : A047271.P4758711387469422698.a 1 = 3 := by
    simp only [A047271.P4758711387469422698.a]
    exact SequenceMachineLib.rec_of_lt [0, 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb2 : A047271.P4758711387469422698.a 2 = 5 := by
    simp only [A047271.P4758711387469422698.a]
    exact SequenceMachineLib.rec_of_lt [0, 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb3 : A047271.P4758711387469422698.a 3 = 6 := by
    simp only [A047271.P4758711387469422698.a]
    exact SequenceMachineLib.rec_of_lt [0, 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hrec : ∀ m, 4 ≤ m → A047271.P4758711387469422698.a m =
      A047271.P4758711387469422698.a (m - 1) +
        A047271.P4758711387469422698.a (m - 3) -
        A047271.P4758711387469422698.a (m - 4) := by
    intro m hm
    simp only [A047271.P4758711387469422698.a]
    rw [SequenceMachineLib.rec_of_le [0, 3, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hm)]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hfloor : ∀ k : ℕ, ⌊1 / (Nat.gcd 3 k : ℚ) + (2 * k : ℚ)⌋ =
      2 * (k : ℤ) + (if 3 ∣ k then 0 else 1) := by
    intro k
    by_cases hk : 3 ∣ k
    · have hgcd : Nat.gcd 3 k = 3 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_left 3 k) (Nat.dvd_gcd dvd_rfl hk)
      rw [if_pos hk, hgcd, Int.floor_eq_iff]
      push_cast
      constructor
      · have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
        linarith
      · have h13 : (1 : ℚ) / 3 < 1 := by norm_num
        linarith
    · have hgcd : Nat.gcd 3 k = 1 := by
        have hdvd : Nat.gcd 3 k ∣ 3 := Nat.gcd_dvd_left 3 k
        have hpos : 0 < Nat.gcd 3 k := Nat.gcd_pos_of_pos_left k (by norm_num)
        have hle : Nat.gcd 3 k ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
        have hor : Nat.gcd 3 k = 1 ∨ Nat.gcd 3 k = 2 ∨ Nat.gcd 3 k = 3 := by omega
        rcases hor with h | h | h
        · exact h
        · rw [h] at hdvd
          norm_num at hdvd
        · exfalso
          apply hk
          rw [← h]
          exact Nat.gcd_dvd_right 3 k
      rw [if_neg hk, hgcd]
      have harg : (1 / ((1 : ℕ) : ℚ) + (2 * k : ℚ)) = ((2 * (k : ℤ) + 1 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [harg]
      exact Int.floor_intCast _
  by_cases hn : n < 4
  · interval_cases n
    · simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply]
      rw [hb0]
      first | decide | norm_num
    · simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply]
      rw [hb1]
      first | decide | norm_num
    · simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply]
      rw [hb2]
      first | decide | norm_num
    · simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply]
      rw [hb3]
      first | decide | norm_num
  · have hn4 : 4 ≤ n := by omega
    have e1 : A047271.P4758711387469422698.a (n - 1) =
        2 * ((n - 1 : ℕ) : ℤ) + (if 3 ∣ n - 1 then 0 else 1) := by
      have h := ih (n - 1) (by omega)
      simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply,
        show n - 1 + 1 - 1 = n - 1 by omega, hfloor] at h
      exact h.symm
    have e3 : A047271.P4758711387469422698.a (n - 3) =
        2 * ((n - 3 : ℕ) : ℤ) + (if 3 ∣ n - 3 then 0 else 1) := by
      have h := ih (n - 3) (by omega)
      simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply,
        show n - 3 + 1 - 1 = n - 3 by omega, hfloor] at h
      exact h.symm
    have e4 : A047271.P4758711387469422698.a (n - 4) =
        2 * ((n - 4 : ℕ) : ℤ) + (if 3 ∣ n - 4 then 0 else 1) := by
      have h := ih (n - 4) (by omega)
      simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply,
        show n - 4 + 1 - 1 = n - 4 by omega, hfloor] at h
      exact h.symm
    have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    simp only [P10332221359021159525.a, A047271, SequenceMachineLib.memo_apply,
      show n + 1 - 1 = n by omega]
    rw [hfloor n, hrec n hn4, e1, e3, e4, c1, c3, c4]
    by_cases hdn : 3 ∣ n
    · have hd3 : 3 ∣ n - 3 := by omega
      have hd1 : ¬ 3 ∣ n - 1 := by omega
      have hd4 : ¬ 3 ∣ n - 4 := by omega
      rw [if_pos hdn, if_pos hd3, if_neg hd1, if_neg hd4]
      ring
    · have hd3 : ¬ 3 ∣ n - 3 := by omega
      by_cases hd1 : 3 ∣ n - 1
      · have hd4 : 3 ∣ n - 4 := by omega
        rw [if_neg hdn, if_neg hd3, if_pos hd1, if_pos hd4]
        ring
      · have hd4 : ¬ 3 ∣ n - 4 := by omega
        rw [if_neg hdn, if_neg hd3, if_neg hd1, if_neg hd4]
        ring

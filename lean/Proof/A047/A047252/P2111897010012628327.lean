import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[lcm(n+1, n%3), n+2]` -/
theorem A047252.P2111897010012628327.correct : A047252.P2111897010012628327.Spec := by
  unfold P2111897010012628327.Spec
  intro n
  have hpred : (fun j => P2111897010012628327.f1 j < P2111897010012628327.f2 j) =
      (fun j => j % 6 ≠ 2) := by
    funext j
    simp only [P2111897010012628327.f1, P2111897010012628327.f2,
      SequenceMachineLib.memo_apply]
    apply propext
    have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by
      have hlt := Nat.mod_lt j (show 0 < 3 by norm_num)
      omega
    rcases h3 with h | h | h
    · have hlcm : Nat.lcm (j + 1) 0 = 0 := by simp
      rw [h, hlcm]
      omega
    · have hlcm : Nat.lcm (j + 1) 1 = j + 1 := by simp
      rw [h, hlcm]
      omega
    · rcases Nat.even_or_odd j with he | ho
      · have hj2 : j % 2 = 0 := Nat.even_iff.mp he
        have hndvd : ¬ 2 ∣ j + 1 := by omega
        have hgcd : Nat.gcd (j + 1) 2 = 1 := by
          have hdvd1 : Nat.gcd (j + 1) 2 ∣ j + 1 := Nat.gcd_dvd_left _ _
          have hdvd2 : Nat.gcd (j + 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
          have hle : Nat.gcd (j + 1) 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
          have hne0 : Nat.gcd (j + 1) 2 ≠ 0 := by
            intro hz
            rw [hz] at hdvd2
            norm_num at hdvd2
          have hne2 : Nat.gcd (j + 1) 2 ≠ 2 := by
            intro hz
            rw [hz] at hdvd1
            exact hndvd hdvd1
          omega
        have hmul := Nat.gcd_mul_lcm (j + 1) 2
        rw [hgcd] at hmul
        have hlcm : Nat.lcm (j + 1) 2 = 2 * (j + 1) := by omega
        rw [h, hlcm]
        omega
      · have hj2 : j % 2 = 1 := Nat.odd_iff.mp ho
        have hdvd : 2 ∣ j + 1 := by omega
        have hlcm : Nat.lcm (j + 1) 2 = j + 1 :=
          Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl _) hdvd) (Nat.dvd_lcm_left _ _)
        rw [h, hlcm]
        omega
  have hcount : ∀ k : ℕ, ∀ N : ℕ, N ≤ 6 →
      Nat.count (fun j => j % 6 ≠ 2) (6 * k + N) =
        5 * k + Nat.count (fun j => j % 6 ≠ 2) N := by
    intro k
    induction k with
    | zero =>
      intro N _
      simp
    | succ k ih =>
      intro N hN
      have ihN := ih N hN
      rw [show 6 * (k + 1) + N = (6 * k + N) + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.count_succ]
      rw [ihN]
      have hm0 : (6 * k + N) % 6 = N % 6 := by omega
      have hm1 : (6 * k + N + 1) % 6 = (N + 1) % 6 := by omega
      have hm2 : (6 * k + N + 1 + 1) % 6 = (N + 1 + 1) % 6 := by omega
      have hm3 : (6 * k + N + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1) % 6 := by omega
      have hm4 : (6 * k + N + 1 + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1 + 1) % 6 := by omega
      have hm5 : (6 * k + N + 1 + 1 + 1 + 1 + 1) % 6 = (N + 1 + 1 + 1 + 1 + 1) % 6 := by omega
      simp only [hm0, hm1, hm2, hm3, hm4, hm5]
      interval_cases N <;> norm_num [Nat.count_succ] <;> ring
  have hBshift : ∀ m : ℕ,
      (6 * ((m + 5) / 5) + (if (m + 5) % 5 < 2 then (m + 5) % 5 else (m + 5) % 5 + 1)) =
        (6 * (m / 5) + (if m % 5 < 2 then m % 5 else m % 5 + 1)) + 6 := by
    intro m
    have hdiv : (m + 5) / 5 = m / 5 + 1 := by omega
    have hmod : (m + 5) % 5 = m % 5 := by omega
    rw [hdiv, hmod]
    ring
  have hSeq : ∀ m : ℕ, A047252.P1494296195459283499.a m =
      ((6 * (m / 5) + (if m % 5 < 2 then m % 5 else m % 5 + 1) : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm6 : m < 6
      · interval_cases m <;> norm_num [A047252.P1494296195459283499.a,
          SequenceMachineLib.rec_of_lt]
      · have hm6le : 6 ≤ m := by omega
        have hstep : A047252.P1494296195459283499.a m =
            A047252.P1494296195459283499.a (m - 1) +
              A047252.P1494296195459283499.a (m - 5) -
                A047252.P1494296195459283499.a (m - 6) := by
          have hrec := SequenceMachineLib.rec_of_le
            ([0, 1, 3, 4, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6))
            (by simpa using hm6le)
          simpa [A047252.P1494296195459283499.a, show m - 1 < m by omega,
            show m - 5 < m by omega, show m - 6 < m by omega] using hrec
        rw [hstep, ih (m - 1) (by omega), ih (m - 5) (by omega), ih (m - 6) (by omega)]
        have hs5 : (6 * (m / 5) + (if m % 5 < 2 then m % 5 else m % 5 + 1)) =
            (6 * ((m - 5) / 5) + (if (m - 5) % 5 < 2 then (m - 5) % 5 else (m - 5) % 5 + 1)) + 6 := by
          have hh := hBshift (m - 5)
          rwa [Nat.sub_add_cancel (show 5 ≤ m by omega)] at hh
        have hs1 : (6 * ((m - 1) / 5) + (if (m - 1) % 5 < 2 then (m - 1) % 5 else (m - 1) % 5 + 1)) =
            (6 * ((m - 6) / 5) + (if (m - 6) % 5 < 2 then (m - 6) % 5 else (m - 6) % 5 + 1)) + 6 := by
          have hh := hBshift (m - 6)
          have he : m - 6 + 5 = m - 1 := by omega
          rwa [he] at hh
        have hs5z : ((6 * (m / 5) + (if m % 5 < 2 then m % 5 else m % 5 + 1) : ℕ) : ℤ) =
            ((6 * ((m - 5) / 5) + (if (m - 5) % 5 < 2 then (m - 5) % 5 else (m - 5) % 5 + 1) : ℕ) : ℤ) + 6 := by
          exact_mod_cast hs5
        have hs1z : ((6 * ((m - 1) / 5) + (if (m - 1) % 5 < 2 then (m - 1) % 5 else (m - 1) % 5 + 1) : ℕ) : ℤ) =
            ((6 * ((m - 6) / 5) + (if (m - 6) % 5 < 2 then (m - 6) % 5 else (m - 6) % 5 + 1) : ℕ) : ℤ) + 6 := by
          exact_mod_cast hs1
        linarith
  obtain ⟨q, r, hr, hn_eq⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  have hoff_count : Nat.count (fun j => j % 6 ≠ 2) (if r < 2 then r else r + 1) = r := by
    interval_cases r <;> decide
  have ho_lt : (if r < 2 then r else r + 1) < 6 := by
    interval_cases r <;> norm_num
  have ho_ne : (if r < 2 then r else r + 1) ≠ 2 := by
    interval_cases r <;> norm_num
  have hBn : (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) =
      6 * q + (if r < 2 then r else r + 1) := by
    have hdiv : n / 5 = q := by omega
    have hmod : n % 5 = r := by omega
    rw [hdiv, hmod]
  have hp_val : (fun j => j % 6 ≠ 2)
      (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) := by
    show (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) % 6 ≠ 2
    rw [hBn]
    have hmod : (6 * q + (if r < 2 then r else r + 1)) % 6 =
        (if r < 2 then r else r + 1) := by omega
    rw [hmod]
    exact ho_ne
  have hcount_val : Nat.count (fun j => j % 6 ≠ 2)
      (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) = n := by
    rw [hBn, hcount q _ ho_lt.le, hoff_count]
    omega
  have hnth : Nat.nth (fun j => j % 6 ≠ 2) n =
      (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) := by
    have hh : Nat.nth (fun j => j % 6 ≠ 2)
        (Nat.count (fun j => j % 6 ≠ 2)
          (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1))) =
        (6 * (n / 5) + (if n % 5 < 2 then n % 5 else n % 5 + 1)) :=
      Nat.nth_count hp_val
    rwa [hcount_val] at hh
  have ha : P2111897010012628327.a n =
      Nat.nth (fun j => j % 6 ≠ 2) n := by
    simp only [P2111897010012628327.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hpred]
  rw [ha, hnth]
  simp only [A047252, Nat.add_sub_cancel]
  exact (hSeq n).symm

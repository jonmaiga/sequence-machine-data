import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, n*gcd(6, n+1)]` -/
theorem A047255.P12952111428100009076.correct : A047255.P12952111428100009076.Spec := by
  have hfun : (fun j => P12952111428100009076.f1 j < P12952111428100009076.f2 j) =
      (fun j => j < j * Nat.gcd 6 (j + 1)) := by
    funext j
    simp [P12952111428100009076.f1, P12952111428100009076.f2]
  have ha_eq : ∀ k, P12952111428100009076.a k =
      Nat.nth (fun j => j < j * Nat.gcd 6 (j + 1)) k := by
    intro k
    simp [P12952111428100009076.a, SequenceMachineLib.nth_eq, hfun]
  have hb4 : ∀ n, P1071511240433996966.a (n + 4) =
      P1071511240433996966.a n + 6 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [1, 2, 3, 5]
      (fun n a => a (n - 4) + 6) (n := n + 4) (by simp)
    simp only [P1071511240433996966.a]
    rw [h]
    simp [show n + 4 - 4 = n by omega, show n < n + 4 by omega]
  have hb_small : ∀ r, r < 4 → P1071511240433996966.a r =
      (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5) := by
    intro r hr
    interval_cases r
    · have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
        (fun n a => a (n - 4) + 6) (n := 0) (by decide)
      simpa [P1071511240433996966.a] using h
    · have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
        (fun n a => a (n - 4) + 6) (n := 1) (by decide)
      simpa [P1071511240433996966.a] using h
    · have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
        (fun n a => a (n - 4) + 6) (n := 2) (by decide)
      simpa [P1071511240433996966.a] using h
    · have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
        (fun n a => a (n - 4) + 6) (n := 3) (by decide)
      simpa [P1071511240433996966.a] using h
  have hb_formula : ∀ q r, r < 4 → P1071511240433996966.a (4 * q + r) =
      6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simpa using hb_small r hr
    | succ q ih =>
      intro r hr
      have ih' := ih r hr
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by ring, hb4, ih']
      ring
  have hP : ∀ q i, i ≤ 5 → ((6 * q + i < (6 * q + i) * Nat.gcd 6 (6 * q + i + 1)) ↔
      i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5) := by
    intro q i hi
    interval_cases i
    · have hg : Nat.gcd 6 (6 * q + 0 + 1) = 1 := by
        rw [Nat.gcd_rec, show (6 * q + 0 + 1) % 6 = 1 by omega]; norm_num
      rw [hg]; simp
    · have hg : Nat.gcd 6 (6 * q + 1 + 1) = 2 := by
        rw [Nat.gcd_rec, show (6 * q + 1 + 1) % 6 = 2 by omega]; norm_num
      rw [hg]; simp
    · have hg : Nat.gcd 6 (6 * q + 2 + 1) = 3 := by
        rw [Nat.gcd_rec, show (6 * q + 2 + 1) % 6 = 3 by omega]; norm_num
      rw [hg]; simp
    · have hg : Nat.gcd 6 (6 * q + 3 + 1) = 2 := by
        rw [Nat.gcd_rec, show (6 * q + 3 + 1) % 6 = 4 by omega]; norm_num
      rw [hg]; simp
    · have hg : Nat.gcd 6 (6 * q + 4 + 1) = 1 := by
        rw [Nat.gcd_rec, show (6 * q + 4 + 1) % 6 = 5 by omega]; norm_num
      rw [hg]; simp
    · have hg : Nat.gcd 6 (6 * q + 5 + 1) = 6 := by
        rw [Nat.gcd_rec, show (6 * q + 5 + 1) % 6 = 0 by omega]; norm_num
      rw [hg]; simp
  have hcount_step : ∀ q, Nat.count (fun j => j < j * Nat.gcd 6 (j + 1)) (6 * q) = 4 * q →
      ∀ t, t ≤ 6 → Nat.count (fun j => j < j * Nat.gcd 6 (j + 1)) (6 * q + t) =
        4 * q + (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1 else
          if t = 3 then 2 else if t = 4 then 3 else if t = 5 then 3 else 4) := by
    intro q hq t
    induction t with
    | zero =>
      intro _
      simpa using hq
    | succ t ih =>
      intro ht
      have ht5 : t ≤ 5 := by omega
      have ih' := ih (by omega)
      have hp := hP q t ht5
      rw [show 6 * q + (t + 1) = (6 * q + t) + 1 by ring, Nat.count_succ, ih']
      interval_cases t <;> simp [hp] <;> omega
  have hblock : ∀ q, Nat.count (fun j => j < j * Nat.gcd 6 (j + 1)) (6 * q) = 4 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h6 := hcount_step q ih 6 (by norm_num)
      rw [show 6 * (q + 1) = 6 * q + 6 by ring, h6]; norm_num; ring
  intro n
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt n (by norm_num), by omega⟩
  have hb_eq := hb_formula q r hr
  have hRHS : A047255 (4 * q + r + 1) =
      (P1071511240433996966.a (4 * q + r) : ℤ) := by
    simp [A047255]
  have hnat : P12952111428100009076.a (4 * q + r) =
      P1071511240433996966.a (4 * q + r) := by
    rw [ha_eq, hb_eq]
    have hPm : 6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5) <
        (6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5)) *
          Nat.gcd 6 (6 * q +
            (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5) + 1) := by
      interval_cases r
      · show 6 * q + 1 < (6 * q + 1) * Nat.gcd 6 (6 * q + 1 + 1)
        exact (hP q 1 (by norm_num)).mpr (by norm_num)
      · show 6 * q + 2 < (6 * q + 2) * Nat.gcd 6 (6 * q + 2 + 1)
        exact (hP q 2 (by norm_num)).mpr (by norm_num)
      · show 6 * q + 3 < (6 * q + 3) * Nat.gcd 6 (6 * q + 3 + 1)
        exact (hP q 3 (by norm_num)).mpr (by norm_num)
      · show 6 * q + 5 < (6 * q + 5) * Nat.gcd 6 (6 * q + 5 + 1)
        exact (hP q 5 (by norm_num)).mpr (by norm_num)
    have hcountm : Nat.count (fun j => j < j * Nat.gcd 6 (j + 1))
        (6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5)) =
        4 * q + r := by
      interval_cases r
      · simpa using hcount_step q (hblock q) 1 (by norm_num)
      · simpa using hcount_step q (hblock q) 2 (by norm_num)
      · simpa using hcount_step q (hblock q) 3 (by norm_num)
      · simpa using hcount_step q (hblock q) 5 (by norm_num)
    have hnth : Nat.nth (fun j => j < j * Nat.gcd 6 (j + 1))
        (Nat.count (fun j => j < j * Nat.gcd 6 (j + 1))
          (6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5))) =
        6 * q + (if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else 5) :=
      Nat.nth_count hPm
    rw [hcountm] at hnth
    exact hnth
  rw [hRHS]
  exact_mod_cast hnat

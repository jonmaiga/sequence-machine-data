import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n²+3, 7)]` -/
theorem A047299.P1765322621704916113.correct : A047299.P1765322621704916113.Spec := by
  intro n
  have hval0 : ∀ j : ℕ, SequenceMachineLib.valuation (j ^ 2 + 3) 7 = 0 ↔
      ¬ 7 ∣ j ^ 2 + 3 := by
    intro j
    by_cases hd : 7 ∣ j ^ 2 + 3
    · have hcond : 2 ≤ 7 ∧ 0 < j ^ 2 + 3 ∧ 7 ∣ j ^ 2 + 3 :=
        ⟨by norm_num, by positivity, hd⟩
      have hv : SequenceMachineLib.valuation (j ^ 2 + 3) 7 =
          SequenceMachineLib.valuation ((j ^ 2 + 3) / 7) 7 + 1 := by
        nth_rewrite 1 [SequenceMachineLib.valuation.eq_1]
        rw [dif_pos hcond]
      rw [hv]
      simp [hd]
    · have hcond : ¬ (2 ≤ 7 ∧ 0 < j ^ 2 + 3 ∧ 7 ∣ j ^ 2 + 3) := by
        intro h
        exact hd h.2.2
      have hv : SequenceMachineLib.valuation (j ^ 2 + 3) 7 = 0 := by
        rw [SequenceMachineLib.valuation.eq_1, dif_neg hcond]
      simp [hv, hd]
  have hdiv_iff : ∀ j : ℕ, (7 ∣ j ^ 2 + 3) ↔ (j % 7 = 2 ∨ j % 7 = 5) := by
    intro j
    have hmod : (j ^ 2 + 3) % 7 = ((j % 7) ^ 2 + 3) % 7 := by
      simp [pow_two, Nat.add_mod, Nat.mul_mod]
    have hdvd : (7 ∣ j ^ 2 + 3) ↔ (j ^ 2 + 3) % 7 = 0 := by omega
    rw [hdvd, hmod]
    have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
        j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
      have hr : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  have hp_iff : ∀ j : ℕ, (P1765322621704916113.f1 j = P1765322621704916113.f2 j) ↔
      (j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 6) := by
    intro j
    have hr : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
    simp only [P1765322621704916113.f1, P1765322621704916113.f2,
      SequenceMachineLib.memo_apply]
    have hcomm : (0 = SequenceMachineLib.valuation (j ^ 2 + 3) 7) ↔
        SequenceMachineLib.valuation (j ^ 2 + 3) 7 = 0 := eq_comm
    rw [hcomm, hval0 j, hdiv_iff j]
    constructor <;> intro h <;> omega
  have count_ext_local : ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ j, P j ↔ Q j) → ∀ n : ℕ, Nat.count P n = Nat.count Q n := by
    intro P Q instP instQ h n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      by_cases hp : P n
      · have hq : Q n := (h n).mp hp
        simp [hp, hq]
      · have hq : ¬ Q n := fun hq => hp ((h n).mpr hq)
        simp [hp, hq]
  have count_add_local : ∀ (P : ℕ → Prop) [DecidablePred P] (m n : ℕ),
      Nat.count P (m + n) = Nat.count P m + Nat.count (fun k => P (m + k)) n := by
    intro P instP m n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmn : m + (n + 1) = (m + n) + 1 := by ring
      rw [hmn, Nat.count_succ, ih, Nat.count_succ]
      by_cases hp : P (m + n) <;> simp [hp] <;> omega
  have hcount_pmod : ∀ m : ℕ,
      Nat.count (fun j => P1765322621704916113.f1 j = P1765322621704916113.f2 j) m =
        Nat.count (fun j => j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨
          j % 7 = 6) m :=
    fun m => count_ext_local _ _ hp_iff m
  have hshift : ∀ q s : ℕ, s ≤ 7 →
      Nat.count (fun k => (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) ((7 * q + s) + k)) 7 = 5 := by
    intro q s hs
    have e : Nat.count (fun k => (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) ((7 * q + s) + k)) 7 =
        Nat.count (fun k => (s + k) % 7 = 0 ∨ (s + k) % 7 = 1 ∨
          (s + k) % 7 = 3 ∨ (s + k) % 7 = 4 ∨ (s + k) % 7 = 6) 7 := by
      apply count_ext_local
      intro k
      show P1765322621704916113.f1 ((7 * q + s) + k) =
          P1765322621704916113.f2 ((7 * q + s) + k) ↔ _
      rw [hp_iff]
      have hm : ((7 * q + s) + k) % 7 = (s + k) % 7 := by omega
      rw [hm]
    rw [e]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨
        s = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcount7 : ∀ q s : ℕ, s ≤ 7 →
      Nat.count (fun j => P1765322621704916113.f1 j = P1765322621704916113.f2 j)
        (7 * q + s) =
        5 * q + Nat.count (fun j => P1765322621704916113.f1 j =
          P1765322621704916113.f2 j) s := by
    intro q
    induction q with
    | zero =>
      intro s hs
      simp
    | succ q ih =>
      intro s hs
      have hstep : 7 * (q + 1) + s = (7 * q + s) + 7 := by ring
      rw [hstep, count_add_local, ih s hs, hshift q s hs]
      omega
  have nth_of_count : ∀ N M : ℕ,
      P1765322621704916113.f1 M = P1765322621704916113.f2 M →
      Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) M = N →
      Nat.nth (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) N = M := by
    intro N M hpM hcount
    rw [← hcount]
    exact Nat.nth_count hpM
  have hfloor_of : ∀ N M : ℕ, 5 * M ≤ 7 * N + 2 → 7 * N + 2 < 5 * M + 5 →
      (M : ℤ) = ⌊((7 * (N + 1) : ℤ) - 5 : ℚ) / 5⌋ := by
    intro N M h1 h2
    have h1Q : (5 * (M : ℚ) ≤ 7 * (N : ℚ) + 2) := by exact_mod_cast h1
    have h2Q : (7 * (N : ℚ) + 2 < 5 * (M : ℚ) + 5) := by exact_mod_cast h2
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have key : ∀ N q r off : ℕ, off ≤ 7 → N = 5 * q + r →
      Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) off = r →
      P1765322621704916113.f1 (7 * q + off) =
        P1765322621704916113.f2 (7 * q + off) →
      5 * (7 * q + off) ≤ 7 * N + 2 → 7 * N + 2 < 5 * (7 * q + off) + 5 →
      ((Nat.nth (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) N : ℕ) : ℤ) =
        ⌊((7 * (N + 1) : ℤ) - 5 : ℚ) / 5⌋ := by
    intro N q r off hoff hN hcount_off hpM hb1 hb2
    have hcountM : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) (7 * q + off) = N := by
      rw [hcount7 q off hoff, hcount_off]
      omega
    have hnth := nth_of_count N (7 * q + off) hpM hcountM
    rw [hnth]
    exact hfloor_of N (7 * q + off) hb1 hb2
  simp only [P1765322621704916113.a, A047299,
    A047299.P833141866872838248.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel, SequenceMachineLib.nth_eq]
  have hr_cases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have hr : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hr_cases with hr | hr | hr | hr | hr
  · have hN : n = 5 * (n / 5) + 0 := by omega
    have hcoff : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) 0 = 0 := by
      rw [hcount_pmod]
      decide
    have hpM : P1765322621704916113.f1 (7 * (n / 5) + 0) =
        P1765322621704916113.f2 (7 * (n / 5) + 0) := by
      rw [hp_iff]
      have hm : (7 * (n / 5) + 0) % 7 = 0 := by omega
      rw [hm]
      simp
    have hb1 : 5 * (7 * (n / 5) + 0) ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < 5 * (7 * (n / 5) + 0) + 5 := by omega
    exact key n (n / 5) 0 0 (by norm_num) hN hcoff hpM hb1 hb2
  · have hN : n = 5 * (n / 5) + 1 := by omega
    have hcoff : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) 1 = 1 := by
      rw [hcount_pmod]
      decide
    have hpM : P1765322621704916113.f1 (7 * (n / 5) + 1) =
        P1765322621704916113.f2 (7 * (n / 5) + 1) := by
      rw [hp_iff]
      have hm : (7 * (n / 5) + 1) % 7 = 1 := by omega
      rw [hm]
      simp
    have hb1 : 5 * (7 * (n / 5) + 1) ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < 5 * (7 * (n / 5) + 1) + 5 := by omega
    exact key n (n / 5) 1 1 (by norm_num) hN hcoff hpM hb1 hb2
  · have hN : n = 5 * (n / 5) + 2 := by omega
    have hcoff : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) 3 = 2 := by
      rw [hcount_pmod]
      decide
    have hpM : P1765322621704916113.f1 (7 * (n / 5) + 3) =
        P1765322621704916113.f2 (7 * (n / 5) + 3) := by
      rw [hp_iff]
      have hm : (7 * (n / 5) + 3) % 7 = 3 := by omega
      rw [hm]
      simp
    have hb1 : 5 * (7 * (n / 5) + 3) ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < 5 * (7 * (n / 5) + 3) + 5 := by omega
    exact key n (n / 5) 2 3 (by norm_num) hN hcoff hpM hb1 hb2
  · have hN : n = 5 * (n / 5) + 3 := by omega
    have hcoff : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) 4 = 3 := by
      rw [hcount_pmod]
      decide
    have hpM : P1765322621704916113.f1 (7 * (n / 5) + 4) =
        P1765322621704916113.f2 (7 * (n / 5) + 4) := by
      rw [hp_iff]
      have hm : (7 * (n / 5) + 4) % 7 = 4 := by omega
      rw [hm]
      simp
    have hb1 : 5 * (7 * (n / 5) + 4) ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < 5 * (7 * (n / 5) + 4) + 5 := by omega
    exact key n (n / 5) 3 4 (by norm_num) hN hcoff hpM hb1 hb2
  · have hN : n = 5 * (n / 5) + 4 := by omega
    have hcoff : Nat.count (fun j => P1765322621704916113.f1 j =
        P1765322621704916113.f2 j) 6 = 4 := by
      rw [hcount_pmod]
      decide
    have hpM : P1765322621704916113.f1 (7 * (n / 5) + 6) =
        P1765322621704916113.f2 (7 * (n / 5) + 6) := by
      rw [hp_iff]
      have hm : (7 * (n / 5) + 6) % 7 = 6 := by omega
      rw [hm]
      simp
    have hb1 : 5 * (7 * (n / 5) + 6) ≤ 7 * n + 2 := by omega
    have hb2 : 7 * n + 2 < 5 * (7 * (n / 5) + 6) + 5 := by omega
    exact key n (n / 5) 4 6 (by norm_num) hN hcoff hpM hb1 hb2

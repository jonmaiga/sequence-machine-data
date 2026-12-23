import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[2*or(1, n)]+n` -/
theorem A047260.P15041096940497557664.correct : A047260.P15041096940497557664.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hp : ∀ j : ℕ, (n < P15041096940497557664.f1 j) ↔
      n < 4 * (j / 2) + 2 := by
    intro j
    simp only [P15041096940497557664.f1, SequenceMachineLib.memo_apply, hlor j]
    omega
  have hm_p : n < P15041096940497557664.f1 (2 * ((n + 2) / 4)) := by
    rw [hp]
    omega
  have hm_not : ∀ j : ℕ, j < 2 * ((n + 2) / 4) →
      ¬ (n < P15041096940497557664.f1 j) := by
    intro j hj hpj
    rw [hp j] at hpj
    omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ (n < P15041096940497557664.f1 j)) →
      Nat.count (fun j => n < P15041096940497557664.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ (n < P15041096940497557664.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ (n < P15041096940497557664.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => n < P15041096940497557664.f1 j)
      (2 * ((n + 2) / 4)) = 0 := hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => n < P15041096940497557664.f1 j) 0 =
      2 * ((n + 2) / 4) := by
    have h := Nat.nth_count (p := fun j => n < P15041096940497557664.f1 j) hm_p
    rw [hcount] at h
    exact h
  have hb0 : P13222535487743843889.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb1 : P13222535487743843889.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb2 : P13222535487743843889.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb3 : P13222535487743843889.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P13222535487743843889.a] using h
  have hb_aux : ∀ N m : ℕ, m < N →
      P13222535487743843889.a m = m + 2 * ((m + 2) / 4) := by
    intro N
    induction N with
    | zero =>
        intro m hm
        omega
    | succ N ihN =>
        intro m hm
        by_cases h4 : m < 4
        · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
        · have hge : 4 ≤ m := by omega
          have hlt : m - 4 < m := by omega
          have ih := ihN (m - 4) (by omega)
          have hstep : P13222535487743843889.a m =
              P13222535487743843889.a (m - 4) + 6 := by
            have hle : ([0, 1, 4, 5] : List ℕ).length ≤ m := by
              simpa using hge
            have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 5] : List ℕ)
              (fun n a => a (n - 4) + 6) hle
            simpa [P13222535487743843889.a, hlt] using h
          rw [hstep, ih]
          omega
  have hb : ∀ m : ℕ, P13222535487743843889.a m = m + 2 * ((m + 2) / 4) :=
    fun m => hb_aux (m + 1) m (by omega)
  have hnat : P15041096940497557664.a n = P13222535487743843889.a n := by
    simp only [P15041096940497557664.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth, hb n]
    omega
  simp only [A047260, Nat.add_sub_cancel]
  exact_mod_cast hnat

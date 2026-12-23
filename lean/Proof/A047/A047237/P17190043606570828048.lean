import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, 3*n)+2]` -/
theorem A047237.P17190043606570828048.correct : A047237.P17190043606570828048.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf_formula : ∀ j : ℕ, P17190043606570828048.f1 j = 3 * j + 3 - j % 2 := by
    intro j
    simp only [P17190043606570828048.f1, SequenceMachineLib.memo_apply]
    rw [hlor]
    omega
  have hf_res : ∀ j : ℕ,
      P17190043606570828048.f1 j % 6 = 3 ∨ P17190043606570828048.f1 j % 6 = 5 := by
    intro j
    rw [hf_formula j]
    have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj2 with h | h
    · left
      omega
    · right
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P17190043606570828048.f1 j ≠ x) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 4 := by
    intro x
    constructor
    · intro hx
      have hxlt : x % 6 < 6 := by omega
      have hne3 : x % 6 ≠ 3 := by
        intro h3
        apply hx (2 * (x / 6))
        rw [hf_formula]
        have hpar : (2 * (x / 6)) % 2 = 0 := by omega
        rw [hpar]
        omega
      have hne5 : x % 6 ≠ 5 := by
        intro h5
        apply hx (2 * (x / 6) + 1)
        rw [hf_formula]
        have hpar : (2 * (x / 6) + 1) % 2 = 1 := by omega
        rw [hpar]
        omega
      omega
    · intro hx j heq
      have hm := hf_res j
      rw [heq] at hm
      omega
  have ha_eq : ∀ k : ℕ, P17190043606570828048.a k =
      Nat.nth (fun x => ∀ j, P17190043606570828048.f1 j ≠ x) k := by
    intro k
    simp only [P17190043606570828048.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P17190043606570828048.f1 j ≠ x) m =
        m - (m + 2) / 6 - m / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 6 = 3 ∨ m % 6 = 5
      · have hpm : ¬ (∀ j, P17190043606570828048.f1 j ≠ m) := by
          intro hp
          have hres := (hp_iff m).mp hp
          omega
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P17190043606570828048.f1 j ≠ m :=
          (hp_iff m).mpr (by omega)
        rw [if_pos hpm]
        omega
  have hB0 : P11499323888522605392.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P11499323888522605392.a] using h
  have hB1 : P11499323888522605392.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P11499323888522605392.a] using h
  have hB2 : P11499323888522605392.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P11499323888522605392.a] using h
  have hB3 : P11499323888522605392.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 4] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P11499323888522605392.a] using h
  have hBstep : ∀ n : ℕ, 4 ≤ n →
      P11499323888522605392.a n = P11499323888522605392.a (n - 4) + 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 4] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [P11499323888522605392.a, hlt] using h
  have hBn : ∀ n : ℕ,
      (∀ j, P17190043606570828048.f1 j ≠ P11499323888522605392.a n) ∧
        Nat.count (fun x => ∀ j, P17190043606570828048.f1 j ≠ x)
          (P11499323888522605392.a n) = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hB0]
          constructor
          · exact (hp_iff 0).mpr (by omega)
          · rw [hcount]
        · rw [hB1]
          constructor
          · exact (hp_iff 1).mpr (by omega)
          · rw [hcount]
        · rw [hB2]
          constructor
          · exact (hp_iff 2).mpr (by omega)
          · rw [hcount]
        · rw [hB3]
          constructor
          · exact (hp_iff 4).mpr (by omega)
          · rw [hcount]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨IHp, IHc⟩ := IH (n - 4) (by omega)
        have hstep := hBstep n hn4
        constructor
        · rw [hstep]
          apply (hp_iff _).mpr
          have hres := (hp_iff (P11499323888522605392.a (n - 4))).mp IHp
          omega
        · rw [hcount] at IHc
          rw [hcount, hstep]
          omega
  have hpBn := (hBn n).1
  have hcountBn := (hBn n).2
  have hnth : Nat.nth (fun x => ∀ j, P17190043606570828048.f1 j ≠ x) n =
      P11499323888522605392.a n := by
    have h := Nat.nth_count (p := fun x => ∀ j, P17190043606570828048.f1 j ≠ x) hpBn
    rw [hcountBn] at h
    exact h
  have hrhs : A047237 (n + 1) = (P11499323888522605392.a n : ℤ) := by
    simp [A047237]
  rw [ha_eq n, hnth, hrhs]

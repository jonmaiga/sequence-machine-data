import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n-comp[or(3, n)]` -/
theorem A047212.P17123683671186076087.correct : A047212.P17123683671186076087.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 3 j = 4 * (j / 4) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 3 j = 3 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      have hm1 : (4 * (j / 4) + 3) % 2 = 1 := by omega
      have hm3 : (3 : ℕ) % 2 = 1 := rfl
      simp [Nat.testBit_zero, hm1, hm3]
    | succ i =>
      cases i with
      | zero =>
        have hdR : (4 * (j / 4) + 3) / 2 = 2 * (j / 4) + 1 := by omega
        have hmR : (2 * (j / 4) + 1) % 2 = 1 := by omega
        have hd3 : (3 : ℕ) / 2 = 1 := rfl
        simp only [Nat.testBit_succ, hdR, hd3]
        simp [Nat.testBit_zero, hmR]
      | succ k =>
        have hdR2 : (4 * (j / 4) + 3) / 2 = 2 * (j / 4) + 1 := by omega
        have hdR4 : (2 * (j / 4) + 1) / 2 = j / 4 := by omega
        have hdJ : j / 2 / 2 = j / 4 := by omega
        have hd3a : (3 : ℕ) / 2 = 1 := rfl
        have hd3b : (1 : ℕ) / 2 = 0 := rfl
        simp only [Nat.testBit_succ, hdR2, hdR4, hdJ, hd3a, hd3b]
        simp
  have hf1 : ∀ j : ℕ, P17123683671186076087.f1 j = 4 * (j / 4) + 3 := by
    intro j
    simp only [P17123683671186076087.f1, SequenceMachineLib.memo_apply]
    exact hlor j
  have hp_iff : ∀ x : ℕ, (∀ j, P17123683671186076087.f1 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1 x]
      omega
    · intro hx j
      rw [hf1 j]
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P17123683671186076087.f1 j ≠ x) m = m - m / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 3
      · have hpm : ¬ ∀ j, P17123683671186076087.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P17123683671186076087.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P17123683671186076087.f1 j ≠ n + n / 3 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P17123683671186076087.f1 j ≠ x)
      (n + n / 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P17123683671186076087.f1 j ≠ x) n =
      n + n / 3 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P17123683671186076087.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hb : ∀ n, A047212.P2417433116165128359.a n =
      (3 * n : ℤ) - ((n + n / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · have hb0 : A047212.P2417433116165128359.a 0 = 0 :=
          SequenceMachineLib.rec_of_lt [0, 2, 4, 5]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
        have hb1 : A047212.P2417433116165128359.a 1 = 2 :=
          SequenceMachineLib.rec_of_lt [0, 2, 4, 5]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
        have hb2 : A047212.P2417433116165128359.a 2 = 4 :=
          SequenceMachineLib.rec_of_lt [0, 2, 4, 5]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
        have hb3 : A047212.P2417433116165128359.a 3 = 5 :=
          SequenceMachineLib.rec_of_lt [0, 2, 4, 5]
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
        interval_cases n <;> norm_num [hb0, hb1, hb2, hb3]
      · have hrecn : A047212.P2417433116165128359.a n =
            A047212.P2417433116165128359.a (n - 1) +
            A047212.P2417433116165128359.a (n - 3) -
            A047212.P2417433116165128359.a (n - 4) := by
          have hlen : 4 ≤ n := by omega
          unfold A047212.P2417433116165128359.a
          rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hlen)]
          have h1 : n - 1 < n := by omega
          have h3 : n - 3 < n := by omega
          have h4 : n - 4 < n := by omega
          simp [h1, h3, h4]
        rw [hrecn, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
        omega
  have ha_eq : P17123683671186076087.a n =
      (3 * n : ℤ) - ((n + n / 3 : ℕ) : ℤ) := by
    simp only [P17123683671186076087.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth]
  simp only [A047212, Nat.add_sub_cancel]
  rw [ha_eq, hb n]

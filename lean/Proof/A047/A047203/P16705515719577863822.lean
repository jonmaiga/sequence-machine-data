import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[5*xor(1, n)+1]` -/
theorem A047203.P16705515719577863822.correct : A047203.P16705515719577863822.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P16705515719577863822.f1 j = 5 * Nat.xor 1 j + 1 := by
    intro j
    simp only [P16705515719577863822.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P16705515719577863822.f1 j ≠ x) ↔ x % 5 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h (Nat.xor 1 ((x - 1) / 5))
      rw [hf1]
      have hxork : Nat.xor 1 (Nat.xor 1 ((x - 1) / 5)) = (x - 1) / 5 := by
        show (1 : ℕ) ^^^ ((1 : ℕ) ^^^ ((x - 1) / 5)) = (x - 1) / 5
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hxork]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P16705515719577863822.f1 j ≠ x) m = m - (m + 3) / 5 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 1
      · have hpm : ¬ ∀ j, P16705515719577863822.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P16705515719577863822.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P16705515719577863822.f1 j ≠ n + (n + 3) / 4 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P16705515719577863822.f1 j ≠ x)
      (n + (n + 3) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P16705515719577863822.f1 j ≠ x) n =
      n + (n + 3) / 4 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P16705515719577863822.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P16705515719577863822.a k =
      Nat.nth (fun x => ∀ j, P16705515719577863822.f1 j ≠ x) k := by
    intro k
    simp only [P16705515719577863822.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have key : ∀ k : ℕ, A047203.P9378854928714187791.a k =
      ((k + (k + 3) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 5
      · have hseed := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
        simp only [A047203.P9378854928714187791.a]
        rw [hseed]
        interval_cases k <;> first | rfl | decide +revert | norm_num | simp
      · have hk5 : 5 ≤ k := by omega
        have hstep := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk5)
        have h1 : k - 1 < k := by omega
        have h4 : k - 4 < k := by omega
        have h5 : k - 5 < k := by omega
        simp only [A047203.P9378854928714187791.a]
        rw [hstep]
        dsimp only
        rw [if_pos h1, if_pos h4, if_pos h5]
        change A047203.P9378854928714187791.a (k - 1) +
            A047203.P9378854928714187791.a (k - 4) -
            A047203.P9378854928714187791.a (k - 5) =
          ((k + (k + 3) / 4 : ℕ) : ℤ)
        rw [IH (k - 1) h1, IH (k - 4) h4, IH (k - 5) h5]
        have hnat : (k - 1 + ((k - 1) + 3) / 4) + (k - 4 + ((k - 4) + 3) / 4) =
            (k + (k + 3) / 4) + ((k - 5) + ((k - 5) + 3) / 4) := by omega
        have hcast : (((k - 1 + ((k - 1) + 3) / 4) : ℕ) : ℤ) +
            (((k - 4 + ((k - 4) + 3) / 4) : ℕ) : ℤ) =
            (((k + (k + 3) / 4) : ℕ) : ℤ) +
            ((((k - 5) + ((k - 5) + 3) / 4) : ℕ) : ℤ) := by
          exact_mod_cast hnat
        linarith
  have hA : A047203 (n + 1) =
      A047203.P9378854928714187791.a n := rfl
  rw [ha_eq n, hnth, hA, key n]

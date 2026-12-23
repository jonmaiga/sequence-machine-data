import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047274(n+1)+2]` -/
theorem A047314.P17414178980992191299.correct : A047314.P17414178980992191299.Spec := by
  classical
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    simp [A047274.P7752692210425031981.a, SequenceMachineLib.rec_of_lt]
  have hBstep : ∀ n : ℕ, 1 ≤ n →
      A047274.P7752692210425031981.a n =
        7 * ((n : ℤ) + 1) - A047274.P7752692210425031981.a (n - 1) - 13 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have hr := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n) (by simp; omega)
    simp only [A047274.P7752692210425031981.a, SequenceMachineLib.memo_apply]
    rw [hr]
    simp [hlt] <;> ring
  have hBpair : ∀ k : ℕ,
      A047274.P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
        A047274.P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · have h1 := hBstep 1 (by omega)
        simpa [hB0] using h1
    | succ k ih =>
      have hEven : A047274.P7752692210425031981.a (2 * k + 2) =
          7 * (((k + 1 : ℕ) : ℤ)) := by
        have h := hBstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih.2] at h
        rw [h]
        push_cast
        ring
      have hOdd : A047274.P7752692210425031981.a (2 * k + 3) =
          7 * (((k + 1 : ℕ) : ℤ)) + 1 := by
        have h := hBstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hEven] at h
        rw [h]
        push_cast
        ring
      have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
      have e2 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e1, e2]
      exact ⟨hEven, hOdd⟩
  have hf1 : ∀ j, P17414178980992191299.f1 j =
      A047274.P7752692210425031981.a j + 2 := by
    intro j
    simp [P17414178980992191299.f1, A047274]
  have hp : ∀ x : ℕ, (∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1, (hBpair (x / 7)).1]
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1, (hBpair (x / 7)).2]
        omega
    · intro h j hj
      rw [hf1] at hj
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hj2 : j = 2 * k := by omega
        rw [hj2, (hBpair k).1] at hj
        have hx : x % 7 = 2 := by omega
        exact h.1 hx
      · rw [hk, (hBpair k).2] at hj
        have hx : x % 7 = 3 := by omega
        exact h.2 hx
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) m =
        m - ((m + 4) / 7 + (m + 3) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hm
      · have hm8 := (hp m).mp hm
        omega
      · have hm8 : m % 7 = 2 ∨ m % 7 = 3 := by
          by_contra hc
          push_neg at hc
          exact hm ((hp m).mpr hc)
        omega
  have hinf : {x : ℕ | ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    exact (hp _).mpr ⟨by omega, by omega⟩
  have hshift : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) (k + 5) =
        Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) k + 7 := by
    intro k
    have hmem1 := Nat.nth_mem_of_infinite hinf (k + 5)
    have hc1 := Nat.count_nth_of_infinite hinf (k + 5)
    have hmem0 := Nat.nth_mem_of_infinite hinf k
    have hc0 := Nat.count_nth_of_infinite hinf k
    rw [hcount] at hc1 hc0
    have hm1 := (hp _).mp hmem1
    have hm0 := (hp _).mp hmem0
    omega
  have hC0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero] <;> decide
  have hC1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC0, mul_zero, zero_mul,
        mul_one, one_mul, add_zero, zero_add, sub_zero] <;> decide
  have hC2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC0, hC1, mul_zero, zero_mul,
        mul_one, one_mul, add_zero, zero_add, sub_zero] <;> decide
  have hC3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC0, hC1, hC2, mul_zero, zero_mul,
        mul_one, one_mul, add_zero, zero_add, sub_zero] <;> decide
  have hC4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC0, hC1, hC2, hC3, mul_zero,
        zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero] <;> decide
  have hC5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply] <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hC0, hC1, hC2, hC3, hC4, mul_zero,
        zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero] <;> decide
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := by decide
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := by decide
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := by decide
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := by decide
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := by decide
  have hmain : ∀ n : ℕ,
      (Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n : ℤ) =
        SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : n < 6
      · have hmem := Nat.nth_mem_of_infinite hinf n
        have hc := Nat.count_nth_of_infinite hinf n
        rw [hcount] at hc
        have hm := (hp _).mp hmem
        have hm1 := hm.1
        have hm2 := hm.2
        have hmod : Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 = 0 ∨
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 = 1 ∨
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 = 4 ∨
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 = 5 ∨
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 = 6 := by
          have hltmod : Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n % 7 < 7 :=
            Nat.mod_lt _ (by omega)
          omega
        interval_cases n <;>
          simp only [hC0, hC1, hC2, hC3, hC4, hC5] <;>
          rcases hmod with hmod' | hmod' | hmod' | hmod' | hmod' <;> omega
      · push_neg at hn6
        have hrec := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1]
          [1, -1, 0, 0, 0, -1, 1] n (by simp; omega) (by simp; omega)
        have hrec2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
              SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
                SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          rw [hrec]
          simp [Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] <;> ring
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        have hd1' : Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) (n - 1) =
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) (n - 6) + 7 := by
          have h := hshift (n - 6)
          rwa [show n - 6 + 5 = n - 1 by omega] at h
        have hd0' : Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) n =
            Nat.nth (fun x => ∀ j, P17414178980992191299.f1 j ≠ (x : ℤ)) (n - 5) + 7 := by
          have h := hshift (n - 5)
          rwa [show n - 5 + 5 = n by omega] at h
        rw [hrec2, ← ih1, ← ih5, ← ih6, hd0', hd1']
        push_cast
        ring
  intro n
  have hn := hmain n
  simp only [P17414178980992191299.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047314, P876396491960630630.a, Nat.add_sub_cancel]
  exact hn

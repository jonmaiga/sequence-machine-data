import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-1)+6]` with `a(0)=1` -/
theorem A047248.P297972082172713716.correct : A047248.P297972082172713716.Spec := by
  classical
  have hf0 : A047248.P297972082172713716.f1 0 = 1 := by
    have h0 := SequenceMachineLib.rec_of_lt ([1] : List ℕ) (fun n f1 => f1 (n - 1) + 6) (n := 0) (by simp)
    unfold A047248.P297972082172713716.f1
    rw [h0]
    simp
  have hfstep : ∀ n, A047248.P297972082172713716.f1 (n + 1) = A047248.P297972082172713716.f1 n + 6 := by
    intro n
    have hrec := SequenceMachineLib.rec_of_le ([1] : List ℕ) (fun n f1 => f1 (n - 1) + 6) (n := n + 1) (by simp only [List.length_cons, List.length_nil]; omega)
    unfold A047248.P297972082172713716.f1
    rw [hrec]
    simp
  have hf : ∀ n, A047248.P297972082172713716.f1 n = 6 * n + 1 := by
    intro n
    induction n with
    | zero => simpa using hf0
    | succ n ih =>
      rw [hfstep n, ih]
      ring
  have hp_iff : ∀ x, (∀ j, A047248.P297972082172713716.f1 j ≠ x) ↔ x % 6 ≠ 1 := by
    intro x
    constructor
    · intro hx hmod
      exact hx (x / 6) (by rw [hf (x / 6)]; omega)
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hinf : {x | ∀ j, A047248.P297972082172713716.f1 j ≠ x}.Infinite := by
    intro hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    have hmem6 : ∀ j, A047248.P297972082172713716.f1 j ≠ 6 * (b + 1) := by
      rw [hp_iff]
      omega
    have hle : 6 * (b + 1) ≤ b := hb hmem6
    omega
  have hcount6 : ∀ m, Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) (m + 6) = Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) m + 5 := by
    intro m
    rw [show m + 6 = m + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.count_succ]
    have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
    rcases hmod with h | h | h | h | h | h
    · have a0 : ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
    · have a0 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
    · have a0 : ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
    · have a0 : ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
    · have a0 : ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
    · have a0 : ∀ j, A047248.P297972082172713716.f1 j ≠ m := by rw [hp_iff]; omega
      have a1 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 := by rw [hp_iff]; omega
      have a2 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 := by rw [hp_iff]; omega
      have a3 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a4 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      have a5 : ∀ j, A047248.P297972082172713716.f1 j ≠ m + 1 + 1 + 1 + 1 + 1 := by rw [hp_iff]; omega
      simp [a0, a1, a2, a3, a4, a5] <;> omega
  have hmem : ∀ n, ∀ j, A047248.P297972082172713716.f1 j ≠ A047248.P297972082172713716.a n := by
    intro n
    unfold A047248.P297972082172713716.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact Nat.nth_mem_of_infinite hinf n
  have hcount_a : ∀ n, Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) (A047248.P297972082172713716.a n) = n := by
    intro n
    unfold A047248.P297972082172713716.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact Nat.count_nth_of_infinite hinf n
  have ha_of_count : ∀ m idx, (∀ j, A047248.P297972082172713716.f1 j ≠ m) → Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) m = idx → A047248.P297972082172713716.a idx = m := by
    intro m idx hm hc
    have count_mono : ∀ u v : ℕ, u ≤ v → Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) u ≤ Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) v := by
      intro u v
      induction v with
      | zero =>
        intro huv
        have hu : u = 0 := by omega
        subst hu
        exact le_rfl
      | succ v ih =>
        intro huv
        rw [Nat.count_succ]
        by_cases hle : u ≤ v
        · have ih' := ih hle
          split_ifs <;> omega
        · have hu : u = v + 1 := by omega
          subst hu
          simp [Nat.count_succ]
    have ht_mem : ∀ j, A047248.P297972082172713716.f1 j ≠ Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx := Nat.nth_mem_of_infinite hinf idx
    have ht_count : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) (Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx) = idx := Nat.count_nth_of_infinite hinf idx
    have hEq : Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx = m := by
      rcases lt_trichotomy (Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx) m with hlt | heq | hgt
      · exfalso
        have h1 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) (Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx + 1) = idx + 1 := by
          rw [Nat.count_succ]
          simp [ht_mem, ht_count]
        have h2 := count_mono (Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx + 1) m (by omega)
        omega
      · exact heq
      · exfalso
        have h1 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) (m + 1) = idx + 1 := by
          rw [Nat.count_succ]
          simp [hm, hc]
        have h2 := count_mono (m + 1) (Nat.nth (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) idx) (by omega)
        omega
    unfold A047248.P297972082172713716.a
    simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hEq
  have hshift : ∀ n, A047248.P297972082172713716.a (n + 5) = A047248.P297972082172713716.a n + 6 := by
    intro n
    apply ha_of_count (A047248.P297972082172713716.a n + 6) (n + 5)
    · have hmemn := hmem n
      rw [hp_iff] at hmemn ⊢
      omega
    · rw [hcount6 (A047248.P297972082172713716.a n), hcount_a n]
  have hp0 : ∀ j, A047248.P297972082172713716.f1 j ≠ 0 := by rw [hp_iff]; omega
  have hp1 : ¬ ∀ j, A047248.P297972082172713716.f1 j ≠ 1 := by rw [hp_iff]; omega
  have hp2 : ∀ j, A047248.P297972082172713716.f1 j ≠ 2 := by rw [hp_iff]; omega
  have hp3 : ∀ j, A047248.P297972082172713716.f1 j ≠ 3 := by rw [hp_iff]; omega
  have hp4 : ∀ j, A047248.P297972082172713716.f1 j ≠ 4 := by rw [hp_iff]; omega
  have hp5 : ∀ j, A047248.P297972082172713716.f1 j ≠ 5 := by rw [hp_iff]; omega
  have hp6 : ∀ j, A047248.P297972082172713716.f1 j ≠ 6 := by rw [hp_iff]; omega
  have hc0 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 0 = 0 := by simp
  have hc2 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 2 = 1 := by simp [Nat.count_succ, hp0, hp1]
  have hc3 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 3 = 2 := by simp [Nat.count_succ, hp0, hp1, hp2]
  have hc4 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 4 = 3 := by simp [Nat.count_succ, hp0, hp1, hp2, hp3]
  have hc5 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 5 = 4 := by simp [Nat.count_succ, hp0, hp1, hp2, hp3, hp4]
  have hc6 : Nat.count (fun x => ∀ j, A047248.P297972082172713716.f1 j ≠ x) 6 = 5 := by simp [Nat.count_succ, hp0, hp1, hp2, hp3, hp4, hp5]
  have ha0 : A047248.P297972082172713716.a 0 = 0 := ha_of_count 0 0 hp0 hc0
  have ha1 : A047248.P297972082172713716.a 1 = 2 := ha_of_count 2 1 hp2 hc2
  have ha2 : A047248.P297972082172713716.a 2 = 3 := ha_of_count 3 2 hp3 hc3
  have ha3 : A047248.P297972082172713716.a 3 = 4 := ha_of_count 4 3 hp4 hc4
  have ha4 : A047248.P297972082172713716.a 4 = 5 := ha_of_count 5 4 hp5 hc5
  have ha5 : A047248.P297972082172713716.a 5 = 6 := ha_of_count 6 5 hp6 hc6
  have hb0 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hbrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    rw [SequenceMachineLib.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    norm_num [Finset.sum_range_succ] <;> ring
  have key : ∀ n, (A047248.P297972082172713716.a n : ℤ) = SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]
      · push_neg at hn
        have harec : (A047248.P297972082172713716.a n : ℤ) = (A047248.P297972082172713716.a (n - 1) : ℤ) + (A047248.P297972082172713716.a (n - 5) : ℤ) - (A047248.P297972082172713716.a (n - 6) : ℤ) := by
          have s1 : A047248.P297972082172713716.a n = A047248.P297972082172713716.a (n - 5) + 6 := by
            have hs := hshift (n - 5)
            rwa [show n - 5 + 5 = n by omega] at hs
          have s2 : A047248.P297972082172713716.a (n - 1) = A047248.P297972082172713716.a (n - 6) + 6 := by
            have hs := hshift (n - 6)
            rwa [show n - 6 + 5 = n - 1 by omega] at hs
          omega
        rw [hbrec n hn, harec, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
  intro n
  show (A047248.P297972082172713716.a n : ℤ) = SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
  exact key n
